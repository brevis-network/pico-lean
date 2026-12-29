//! `pico-lean prove`: Lean build and export, native precheck, then a whitelist-mode Pico
//! proof to COMPRESS or a wrap bundle for gnark (Groth16 or PLONK).

use std::path::{Path, PathBuf};

use anyhow::{bail, ensure, Context, Result};
use pico_prover::{Phase, Prover, Stdin};
use pico_vm::{
    emulator::riscv::record::{
        get_prover_hardware_config, gpu_memory_tier_from_env, GpuMemoryTier,
    },
    machine::host_memory::low_memory_host,
};

use crate::{
    advice::{self, Kind, RefusedAs},
    checker::Checker,
    heapsim, kept,
    layout::{self, Layout},
    lean::{self, Toolchain},
    onerun, plonk, precheck, public, rows, safety, split,
    splitprove::{self, AggregatorProof, RootFaults, Unchecked},
    stmt::{self, GuestRequest, PublicStatement},
    vkey::{statement_json, vkey_of_bundle, vkey_of_elf, Program},
    wrap,
};

/// Whether a proof is made in one run of the guest, or in several parts: leaves that each check
/// a segment of the private declarations, and an aggregator that ties them together.
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum SplitMode {
    /// One run when the precheck says it fits; several parts otherwise.
    Auto,
    /// Always one run.
    Never,
    /// Always several parts, whatever the estimate says: for a proof that one run turned out
    /// not to hold, and to see a split on a small proof.
    Always,
}

pub struct ProveArgs {
    pub file: Option<PathBuf>,
    pub theorem: String,
    pub challenge: PathBuf,
    pub project: Option<PathBuf>,
    pub out: PathBuf,
    pub gpu: bool,
    pub elf: Option<PathBuf>,
    /// The guest's checker; it selects the embedded ELF and the statement's `checker_id`.
    pub checker: Checker,
    pub env_args: public::EnvArgs,
    pub execute_only: bool,
    /// Wrap with gnark, as Groth16 or as PLONK; `None` stops at COMPRESS.
    pub wrap: Option<wrap::Options>,
    pub export: Option<PathBuf>,
    pub skip_precheck: bool,
    /// Seconds the native precheck may run before it is stopped.
    pub precheck_timeout: std::num::NonZeroU64,
    pub ignore_heap_estimate: bool,
    /// `None`: one run, or an error when one run does not fit.
    pub split: Option<SplitMode>,
    /// The budgets of one leaf: predicted cycles, and guest heap in MiB.
    pub split_cycles: Option<std::num::NonZeroU64>,
    pub split_heap_mib: Option<std::num::NonZeroU64>,
    /// Disable overlapping GPU leaf proving with CPU leaf row counting during `prove --split`.
    pub no_overlap: bool,
    pub faults: Vec<String>,
    /// Chunk/recursion proofs in flight at once (memory knob); `None` = Pico's default.
    pub concurrency: Option<std::num::NonZeroUsize>,
    /// Prover threads (global rayon pool); `None` = RAYON_NUM_THREADS or all cores.
    pub threads: Option<std::num::NonZeroUsize>,
    /// Emulation replay workers; `None` = 2 below 32 GB, else Pico's default.
    pub emulation_workers: Option<std::num::NonZeroUsize>,
    /// log2 of the instructions per chunk (22 or 23); `None` = chosen from RAM.
    pub chunk_size_log2: Option<u8>,
}

/// Host memory in GiB as Pico reads it (total, or the cgroup limit); 0 when unreadable.
pub(crate) fn host_mem_gib() -> u64 {
    let mut sys = sysinfo::System::new();
    sys.refresh_memory();
    let total = sys.total_memory();
    if total == 0 {
        return 0;
    }
    let bytes = sys
        .cgroup_limits()
        .map_or(total, |l| l.total_memory.min(total));
    bytes >> 30
}

/// Peak resident GiB of a CPU proof with full chunks: `(at concurrency 1, per extra chunk in
/// flight)`, measured on a 25-chunk guest. Each in-flight chunk holds a whole proving working set
/// whose trace shape the whitelist fixes, so guests with fewer chunks than `concurrency` peak
/// lower.
fn cpu_peak_model(chunk_log2: u8) -> (u64, u64) {
    if chunk_log2 <= 22 {
        (62, 55)
    } else {
        (85, 63)
    }
}

/// Room left for the OS and the rest of the process when sizing the defaults.
const HEADROOM_GIB: u64 = 10;

fn cpu_peak_gib(chunk_log2: u8, concurrency: usize) -> u64 {
    let (first, step) = cpu_peak_model(chunk_log2);
    first + step * (concurrency as u64 - 1)
}

/// 2^23 (the stacked height) unless one 2^23 chunk does not fit in RAM: 2^22 peaks about 20 GiB
/// lower, at the cost of more chunks. GPU builds keep 2^23, the size their figures are for.
fn default_chunk_log2(mem_gib: u64) -> u8 {
    if !cfg!(feature = "cuda") && mem_gib > 0 && mem_gib < cpu_peak_gib(23, 1) + HEADROOM_GIB {
        22
    } else {
        23
    }
}

/// The most chunks in flight, up to 4, whose peak fits in RAM; at least 1.
fn default_concurrency(mem_gib: u64, chunk_log2: u8) -> usize {
    (1..=4)
        .rev()
        .find(|&c| cpu_peak_gib(chunk_log2, c) + HEADROOM_GIB <= mem_gib)
        .unwrap_or(1)
}

/// What every proving command does first: refuse the debug switches that dump witness data,
/// and hold `--gpu` to the build. The thread pool is built before, where the command starts
/// (`threads::build_global_pool`).
fn setup(gpu: bool) -> Result<()> {
    safety::refuse_debug_env(std::env::vars_os()).refused_as(Kind::Usage)?;
    check_gpu(gpu).refused_as(Kind::Usage)
}

/// The memory knobs of a proof, from the flags, `PROVE_CONCURRENCY` and the host's RAM.
struct How {
    mem_gib: u64,
    chunk_log2: u8,
    /// `None` with `--gpu` and no figure given ([`concurrency_of`]).
    concurrency: Option<std::num::NonZeroUsize>,
    workers: Option<std::num::NonZeroUsize>,
    /// The `settings:` line.
    line: String,
}

/// The chunk proofs in flight, and how the `settings:` line says it: the flag, else the variable,
/// else on a CPU the most that fit in the host's RAM. With `gpu` it sets nothing, since Pico's GPU
/// pipeline schedules the proofs itself, and the line does not name it; a value that is no number
/// is refused all the same.
fn concurrency_of(
    flag: Option<std::num::NonZeroUsize>,
    variable: Option<&str>,
    gpu: bool,
    mem_gib: u64,
    chunk_log2: u8,
) -> Result<(Option<std::num::NonZeroUsize>, String)> {
    if let Some(n) = flag {
        return Ok((Some(n), n.to_string()));
    }
    // The SDK always passes its own concurrency down, so the variable is applied here.
    if let Some(v) = variable {
        let n: std::num::NonZeroUsize = v
            .trim()
            .parse()
            .with_context(|| format!("PROVE_CONCURRENCY=`{v}` is not a positive integer"))
            .refused_as(Kind::Usage)?;
        return Ok((Some(n), format!("{n} (PROVE_CONCURRENCY)")));
    }
    if gpu {
        return Ok((None, String::new()));
    }
    let n = default_concurrency(mem_gib, chunk_log2);
    Ok((
        std::num::NonZeroUsize::new(n),
        format!("{n} (for {mem_gib} GiB RAM)"),
    ))
}

impl How {
    /// `planned`: the chunk size a stored split was planned at. Its leaves were counted at
    /// that size and are proved only at it, so it comes before this host's default.
    fn resolve(
        gpu: bool,
        concurrency: Option<std::num::NonZeroUsize>,
        emulation_workers: Option<std::num::NonZeroUsize>,
        chunk_size_log2: Option<u8>,
        planned: Option<u8>,
    ) -> Result<Self> {
        let mem_gib = host_mem_gib();
        let chunk_log2 = chunk_size_log2
            .or(planned)
            .unwrap_or_else(|| default_chunk_log2(mem_gib));
        let variable = std::env::var("PROVE_CONCURRENCY").ok();
        let (concurrency, said) =
            concurrency_of(concurrency, variable.as_deref(), gpu, mem_gib, chunk_log2)?;
        let workers = match emulation_workers {
            Some(n) => Some(n),
            None if mem_gib < 32 => std::num::NonZeroUsize::new(2),
            None => None,
        };
        let concurrency_said = match gpu {
            true => String::new(),
            false => format!("concurrency {said}, "),
        };
        let line = format!(
            "settings: {concurrency_said}chunk size 2^{chunk_log2}{}, threads {}, emulation workers {}",
            match (chunk_size_log2, planned) {
                (Some(_), _) => String::new(),
                (None, Some(_)) => " (the plan's)".to_string(),
                (None, None) if chunk_log2 < 23 => format!(" (for {mem_gib} GiB RAM)"),
                (None, None) => " (default)".to_string(),
            },
            rayon::current_num_threads(),
            workers.map_or("Pico default".to_string(), |n| n.to_string())
        );
        Ok(Self {
            mem_gib,
            chunk_log2,
            concurrency,
            workers,
            line,
        })
    }

    /// Print the settings, and a warning when a CPU proof's peak is over the host's RAM.
    fn announce(&self, proving: bool) {
        eprintln!("{}", self.line);
        let on_the_cpu = proving && !cfg!(feature = "cuda");
        if let (true, Some(concurrency)) = (on_the_cpu, self.concurrency) {
            let peak = cpu_peak_gib(self.chunk_log2, concurrency.get());
            if self.mem_gib > 0 && self.mem_gib < peak {
                eprintln!(
                    "WARNING: a proof with this many chunks can peak at about {peak} GiB, more than the \
                     {} GiB of RAM here: expect heavy swapping. Lower --concurrency, use \
                     --chunk-size-log2 22, or prove on a larger host or a GPU",
                    self.mem_gib
                );
            }
        }
    }

    fn split(&self, unchecked: Unchecked) -> splitprove::Settings {
        splitprove::Settings {
            chunk_log2: self.chunk_log2,
            concurrency: self.concurrency,
            emulation_workers: self.workers,
            uncounted: false,
            unchecked,
        }
    }
}

/// The test-only changes to a split's proving that `--fault` asks for: none in a build without
/// the `test-faults` feature.
fn split_faults(faults: &[String]) -> Result<(RootFaults, Unchecked)> {
    #[cfg(feature = "test-faults")]
    return Ok((
        crate::witness::faults::leaf_roots(faults)?,
        crate::witness::faults::unchecked(faults)?,
    ));
    #[cfg(not(feature = "test-faults"))]
    {
        no_faults(faults)?;
        Ok((RootFaults::default(), Unchecked::default()))
    }
}

/// A build without the `test-faults` feature takes no `--fault`.
#[cfg(not(feature = "test-faults"))]
fn no_faults(faults: &[String]) -> Result<()> {
    if !faults.is_empty() {
        return Err(Kind::Usage.of(anyhow::anyhow!(
            "--fault needs a build with the `test-faults` feature"
        )));
    }
    Ok(())
}

impl ProveArgs {
    /// Whether `--elf` is given where a proof made in several parts would not look at it. The
    /// one place it would: a dry run of a build without the leaf guest reads the size of the
    /// heap from that ELF.
    fn elf_unused_by_a_split(&self) -> bool {
        self.elf.is_some()
            && (!self.execute_only || crate::vkey::Program::Leaf.embedded_elf().is_ok())
    }
}

/// `--elf` is for a proof made in one run. A wrap goes with either: gnark wraps the aggregator's
/// proof as it wraps one run's.
fn not_with_a_split(elf: bool) -> Result<()> {
    if elf {
        return Err(Kind::Usage.of(anyhow::anyhow!(
            "--elf names the single-run guest; a proof made in several parts uses the leaf and \
             aggregator programs embedded in this pico-lean. Nothing was proved"
        )));
    }
    Ok(())
}

/// What a command that this tool names has to be given in this build: a build with `cuda`
/// proves, and plans, only with `--gpu`.
pub(crate) fn gpu_flag() -> &'static str {
    if cfg!(feature = "cuda") {
        " --gpu"
    } else {
        ""
    }
}

/// Said before the proving starts, in GPU builds too: gnark's prover runs on the host, after
/// the Pico proof, of one run or of the aggregator.
fn warn_of_plonk_memory(wrap: Option<wrap::System>, mem_gib: u64) {
    let need = plonk::PROVER_PEAK_GIB + plonk::HELD_BESIDE_GIB;
    if wrap == Some(wrap::System::Plonk) && mem_gib > 0 && mem_gib < need {
        eprintln!(
            "WARNING: after the Pico proof, the PLONK wrap's gnark prover needs up to {} GiB of \
             its own, and this host has {mem_gib} GiB of RAM: expect it to swap heavily or to be \
             killed. Prove on a host with {need} GiB or more, or use --groth16",
            plonk::PROVER_PEAK_GIB
        );
    }
}

/// `pico-lean prove`. A proof that is refused for something its author can change leaves a
/// prompt for a coding agent under `private/`, filled in for this command (`advice`).
pub fn run(a: ProveArgs) -> Result<()> {
    let asked = advice::Asked::of(&a);
    let out = Layout::new(&a.out);
    let mut public = Public::default();
    prove(a, &mut public)
        .map_err(|e| advice::with_prompt(e, asked.as_ref()))
        .map_err(|e| public.said_with(e, &out))
}

/// What a run has done with the `public/` an earlier run left it: for the last line of a run
/// that ends with an error.
#[derive(Default)]
enum Public {
    /// Nothing: the run is still at the checks that come before.
    #[default]
    AsItWas,
    /// Taken over (`Layout::take_public`), with the proofs that were moved out of it.
    TakenOver(Vec<layout::Earlier>),
}

impl Public {
    /// Take `public/` over for this run, in the two steps of `Layout`.
    fn take_over(&mut self, out: &Layout) -> Result<()> {
        // What a killed run left under `private/` goes first. A run that fails there has not
        // touched `public/`: it is as it was, and the last line says so.
        out.clear_leftovers()?;
        // Not as it was from here on, even where the move fails: that error says itself what
        // became of the proof.
        *self = Self::TakenOver(Vec::new());
        *self = Self::TakenOver(out.take_public()?);
        Ok(())
    }

    /// The error of the run with its last line: where the proof is that the run moved out of
    /// `public/`, or that the proof `public/` holds is an earlier run's and was not touched.
    fn said_with(&self, e: anyhow::Error, out: &Layout) -> anyhow::Error {
        match self {
            Self::AsItWas => advice::with_public_as_it_was(e, out),
            Self::TakenOver(moved) => advice::with_earlier(e, moved),
        }
    }
}

/// How far a new `prove` has come, for [`forget_the_earlier_run`].
#[derive(Clone, Copy)]
enum Reached {
    /// Its start: nothing is checked yet, not even its flags.
    ItsStart,
    /// The project, its toolchain and the files the run was given are found; nothing is built
    /// yet.
    TheProject,
}

/// What a new `prove` removes of an earlier run on its directory, and what it keeps: the one
/// place that says it, in the order in which it happens.
///
/// 1. At its start, before any refusal ([`Reached::ItsStart`]): what an earlier refused run
///    left for its user to act on, the prompt and the name of the declaration a check stopped
///    at (`advice::forget`). They are the last refused run's, and this run is the next, however
///    it ends: neither outlives the refusal it belongs to, as the guide says.
/// 2. Once the project, its toolchain and the files the run was given are found and the
///    checks are done that need no build ([`prove`] lists them), and before anything is
///    built: the earlier run's public files (`Layout::take_public`). A proof among them is not
///    removed but moved, to `private/earlier/`.
/// 3. Right after ([`Reached::TheProject`]): the split an earlier run stored, whatever this
///    run comes to (`split::forget`). A stored split was checked for the project as it was
///    then, and `prove-leaf` and `aggregate`, which work on what is stored, are to find the
///    split of this run or none. Not earlier: a stored split can be most of an hour of
///    counting, and a `prove` started in the wrong directory, with a mistyped proof file or
///    Challenge, with a wrap whose keys are not there, or on a `public/` whose proof cannot be
///    moved, must not cost it.
/// 4. Not at all: a finished proof that an earlier run made and could not release
///    (`private/release`, `kept`). It stays until this run would start proving, and is
///    released there if it is a proof of exactly what is asked then ([`release_kept`]). A run
///    that is refused before that point leaves it as it is, and says nothing of it.
fn forget_the_earlier_run(out: &Layout, reached: Reached) -> Result<()> {
    match reached {
        Reached::ItsStart => advice::forget(&out.private),
        Reached::TheProject => split::forget(&out.private("split")),
    }
}

/// The directories under `private/` that hold, while the exports are made, the compiled
/// modules Lake names for the proof file and for the Challenge (`lean::ModuleDir`).
const MODULES_OF_THE_PROOF: &str = "modules-of-the-proof";
const MODULES_OF_THE_CHALLENGE: &str = "modules-of-the-challenge";

/// What the flags of a `prove` rule out by themselves: said before anything is read or built.
fn check_flags(a: &ProveArgs, no_expect: bool) -> Result<()> {
    #[cfg(not(feature = "test-faults"))]
    no_faults(&a.faults)?;
    // Without an expected statement there is nothing for the precheck or a proof to match.
    ensure!(
        !no_expect || (a.execute_only && a.skip_precheck),
        "--fault no-expect: needs --execute-only and --skip-precheck"
    );
    // What cannot go with a proof made in several parts is known from the flags alone: said
    // before the export, the keys and every check.
    if a.split == Some(SplitMode::Always) {
        not_with_a_split(a.elf_unused_by_a_split())?;
    }
    // The budgets of a leaf mean nothing to a run that makes no leaves.
    ensure!(
        matches!(a.split, Some(SplitMode::Auto | SplitMode::Always))
            || (a.split_cycles.is_none() && a.split_heap_mib.is_none()),
        "--split-cycles and --split-heap-mib are the budgets of a leaf, and this run makes no \
         leaves (--split never and --checker both make none)"
    );
    ensure!(
        a.split.is_none() || a.checker == Checker::Nanoda,
        "--split is for the default checker: a proof made in several parts is checked by \
         nanoda alone, and `--checker both` has no leaf or aggregator"
    );
    ensure!(
        !(a.skip_precheck && a.split == Some(SplitMode::Always)),
        "--split always needs the native check: leave out --skip-precheck"
    );
    // A proof in several parts is made with the leaf and the aggregator programs of this
    // build. Where the flags ask for one, a build without them says so here, and not after
    // the parts are checked. (`--split auto` asks only once the native check has run.)
    if a.split == Some(SplitMode::Always) && !a.execute_only {
        for program in [Program::Leaf, Program::Agg] {
            program.embedded_elf()?;
        }
    }
    Ok(())
}

fn prove(mut a: ProveArgs, public: &mut Public) -> Result<()> {
    // What an earlier refused run left for its user to act on is not this run's, however this
    // run ends: removed before any refusal. Nothing of a stored split is touched.
    forget_the_earlier_run(&Layout::new(&a.out), Reached::ItsStart)?;
    setup(a.gpu)?;
    // From here on `a.split` is what decides, given or not.
    a.split = chosen_split(a.split, a.checker);
    // Every `prove` that is not refused in the checks below removes the split an earlier run
    // stored here, with its leaf proofs. Asked before anything of a split is changed, in every
    // mode: a run that plans no split would remove them as well.
    split::refuse_over_leaf_proofs(&Layout::new(&a.out).private("split"))?;
    #[cfg(feature = "test-faults")]
    let no_expect = crate::witness::faults::no_expect(&a.faults);
    #[cfg(not(feature = "test-faults"))]
    let no_expect = false;
    check_flags(&a, no_expect).refused_as(Kind::Usage)?;
    let elf_unused_by_a_split = a.elf_unused_by_a_split();

    let anchor = a.file.as_deref().unwrap_or(&a.challenge);
    let project = lean::find_project(anchor, a.project.as_deref())?;
    let mut tc = Toolchain::locate(&project)?;
    // The files this run was given are there: a mistyped path removes nothing of an earlier
    // run, with `--project` as without it.
    for given in a.file.iter().chain(&a.export).chain([&a.challenge]) {
        given
            .canonicalize()
            .with_context(|| format!("`{}`", given.display()))?;
    }
    // A run with `--from-source` has Lake remove build directories under the project's
    // `.lake`: an output directory there would go with one, and the proof of an earlier run
    // that this run is about to keep in it. Refused before the directory is made.
    lean::refuse_an_output_in_lake(&project, &a.out, &a.env_args.from_source)?;
    // These checks come before anything of the project is built, and before anything of an
    // earlier run is moved or removed: what `public/` holds, the guest (a given `--elf` as a
    // program Pico loads), the proof file and the Challenge as files of the project, an export
    // as one of Lean's, the cache directory, the settings, and what a wrap's `prepare` checks
    // of its keys and its backend. A run refused here has changed nothing.
    let mut out = Layout::new(&a.out);
    out.make()?;
    out.require_own_public()?;
    let elf = a
        .checker
        .load_elf(a.elf.as_deref())
        .refused_as(Kind::Usage)?;
    if let Some(given) = &a.elf {
        a.checker
            .refuse_the_other_guest(&elf)
            .refused_as(Kind::Usage)?;
        // Held to what Pico loads, and to the heap that is read from it where the proof is
        // checked: asked here of a file that may be no guest at all.
        require_a_guest_elf(&elf)
            .with_context(|| format!("--elf `{}`", given.display()))
            .refused_as(Kind::Usage)?;
    }
    if let Some(given) = &a.export {
        require_an_export(given)?;
    }
    let proof_file = match (&a.export, &a.file) {
        (None, Some(file)) => Some(lean::ProjectFile::new(&project, file)?),
        _ => None,
    };
    lean::ProjectFile::new(&project, &a.challenge)?;
    public::cache_dir()?;
    let how = How::resolve(
        a.gpu,
        a.concurrency,
        a.emulation_workers,
        a.chunk_size_log2,
        None,
    )?;
    let chunk_log2 = how.chunk_log2;
    let wrap = a
        .wrap
        .take()
        .map(|opts| opts.prepare(&out.public))
        .transpose()?;
    // The project is found and the run is not refused for its options: `public/` is taken
    // over, and a proof it holds is moved under `private/`, with a line that says where. Then
    // the split an earlier run stored goes, before anything is built. In this order: a proof
    // that cannot be moved, on a full disk, refuses the run, and costs the stored split
    // nothing.
    public.take_over(&out)?;
    forget_the_earlier_run(&out, Reached::TheProject)?;
    // Whatever is in public/ at the end is handed to the verifier, so it starts empty in every
    // mode (the files of an earlier run were just moved or removed).
    out.require_empty_public()?;

    // `--from-source`: what is compiled of the packages named goes, before anything is built.
    tc.compile_from_source(&project, &a.env_args.from_source)?;

    // The private export: the proof module's target and everything it uses.
    // Run `lake build` steps sequentially first so `.lake/build` has no writer contention, then
    // run read-only `leanexport` subprocesses, public-environment loading, and Merkle tree
    // construction concurrently.
    let export_path = out.private("export.ndjson");
    let proof = match (&a.export, proof_file) {
        (Some(given), _) => {
            std::fs::copy(given, &export_path).with_context(|| format!("`{}`", given.display()))?;
            None
        }
        (None, Some(proof)) => {
            eprintln!(
                "building and exporting `{}` from module {}",
                a.theorem, proof.module
            );
            let named = tc.build(&project, &proof, &[], &out.private("lake.log"), false)?;
            Some((proof.module, named))
        }
        (None, None) => bail!("give the proof file, or --export"),
    };

    let pub_lake_log = if !no_expect {
        out.private("lake-challenge.log")
    } else {
        public::cache_dir()?.join(format!("lake-public-{}.log", std::process::id()))
    };
    let built = public::build_public(&project, &tc, &a.challenge, &a.env_args, &pub_lake_log)?;
    if no_expect {
        std::fs::remove_file(&pub_lake_log).ok();
    }

    // What the exports read: the compiled modules Lake named for the proof file and for the
    // Challenge, as links in two directories of this run, and no directory of the workspace.
    let proof = proof
        .map(|(module, named)| {
            // What cannot be shown names a module of the proof: it goes to the log.
            let modules = lean::ModuleDir::at(out.private(MODULES_OF_THE_PROOF), &named)
                .map_err(|e| lean::in_the_log(e, "the proof file", &out.private("lake.log")))?;
            Ok::<_, anyhow::Error>((module, modules))
        })
        .transpose()?;
    let public_modules = lean::ModuleDir::at(out.private(MODULES_OF_THE_CHALLENGE), &built.named)?;
    let (export_res, challenge_res, env_res) = std::thread::scope(|scope| {
        let export_job = scope.spawn(|| -> Result<Vec<u8>> {
            if let Some((module, modules)) = &proof {
                tc.export(
                    &project,
                    modules,
                    std::slice::from_ref(module),
                    std::slice::from_ref(&a.theorem),
                    &export_path,
                )
                .map_err(|e| {
                    let kind = advice::kind_of(&e);
                    let said =
                        private_error("exporting the proof failed", e, &out.private("export.log"));
                    kind.of(said)
                })?;
            }
            read_export(&export_path)
        });
        let challenge_job = scope.spawn(|| {
            (!no_expect)
                .then(|| {
                    public::export_challenge_after_build(
                        &project,
                        &tc,
                        &public_modules,
                        &built.module,
                        &a.theorem,
                        &out.private("challenge.ndjson"),
                    )
                })
                .transpose()
        });
        let env_job = scope.spawn(|| -> Result<(public::PublicEnv, stmt::PublicEnvTree)> {
            let env = public::public_env_after_build(
                &project,
                &tc,
                &a.challenge,
                &a.env_args,
                &built.named,
                &public_modules,
            )?;
            let tree = env.tree()?;
            Ok((env, tree))
        });
        (
            export_job.join().unwrap(),
            challenge_job.join().unwrap(),
            env_job.join().unwrap(),
        )
    });
    // The exports are made: the two directories go.
    drop((proof, public_modules));
    let export = export_res?;
    let challenge = challenge_res?;
    #[allow(unused_mut)]
    let (env, mut tree) = env_res?;
    eprintln!("public environment: {}", public::size_of(&env));
    let expected = challenge
        .map(|c| public::expected_statement_with_leaves(&c, &a.theorem, &env, tree.leaves()))
        .transpose()?
        .map(|s| a.checker.stamp(s));

    // The full closure is pruned to what the guest needs: public declarations become Merkle
    // members, private ones keep their records (host side, untrusted).
    #[allow(unused_mut)]
    let mut public_env_root = env.root;
    #[cfg(feature = "test-faults")]
    if let Some(forged) = crate::witness::faults::forge_env(&a.faults, &env)? {
        tree = forged;
        public_env_root = tree.root();
    }
    #[cfg(feature = "test-faults")]
    let bypass = crate::witness::faults::bypass_prune(&a.faults, &export, &tree)?;
    #[cfg(not(feature = "test-faults"))]
    let bypass = None;
    #[allow(unused_mut)]
    let (guest_export, preencoded_bin, mut witness) = match bypass {
        Some((exp, wit)) => (exp, None, wit),
        None => {
            let pruned =
                stmt::pubenv::prune_for_guest_with_binary(&export, &tree).map_err(|e| {
                    // `sorry` is the axiom `sorryAx`, a public name of Lean's whose unit is not
                    // clean of axioms: the pruner refuses an export that holds it.
                    let sorry = e
                        .to_string()
                        .starts_with("policy: sorryAx is a public name ");
                    let said = private_error(
                        "the private export cannot be split for the guest",
                        e,
                        &out.private("prune.log"),
                    );
                    if sorry {
                        Kind::Sorry.of(said)
                    } else {
                        said
                    }
                })?;
            (pruned.export, Some(pruned.export_bin), pruned.witness)
        }
    };
    let guest_export_path = out.private("guest-export.ndjson");
    #[allow(unused_mut)]
    let mut request = GuestRequest {
        target: a.theorem.clone(),
        axiom_whitelist: env.axiom_whitelist.clone(),
        public_env_root,
    };
    let env_root = env.root;
    #[cfg(feature = "test-faults")]
    for f in &a.faults {
        crate::witness::faults::apply(f, &export, &tree, &mut request, &mut witness)?;
        eprintln!("test fault applied: {f}");
    }
    // Raw unpruned export and PublicEnv leaf records are no longer needed once pruned & hashed.
    drop(export);
    drop(env);

    // Fresh per proof, never written anywhere: it keeps the trace commitments from confirming a
    // guessed proof.
    let mut salt = [0u8; 32];
    getrandom::getrandom(&mut salt).map_err(|e| anyhow::anyhow!("OS RNG: {e}"))?;
    let elements = match preencoded_bin {
        Some(bin) => stmt::guest_input_elements_with_binary(&salt, &request, bin, &witness),
        None => {
            stmt::guest_input_elements(&salt, &request, &guest_export, &witness).map_err(|e| {
                private_error(
                    "the guest export cannot be encoded",
                    e,
                    &out.private("encode.log"),
                )
            })?
        }
    };
    drop(witness);
    let (request_path, guest_bin_path, witness_path) = (
        out.private("request.bin"),
        out.private("guest-export.bin"),
        out.private("witness.bin"),
    );
    std::thread::scope(|scope| -> Result<()> {
        let w0 = scope.spawn(|| std::fs::write(&guest_export_path, &guest_export));
        let w1 = scope.spawn(|| std::fs::write(&request_path, &elements[1]));
        let w2 = scope.spawn(|| std::fs::write(&guest_bin_path, &elements[2]));
        let w3 = scope.spawn(|| std::fs::write(&witness_path, &elements[3]));
        w0.join().unwrap()?;
        w1.join().unwrap()?;
        w2.join().unwrap()?;
        w3.join().unwrap()?;
        Ok(())
    })?;

    // What a refusal by the native check is explained from.
    let refused = Refused {
        guest_export: &guest_export,
        export_bin: &guest_bin_path,
        request_bin: &request_path,
        witness_bin: &witness_path,
        out: &out,
        limit: std::time::Duration::from_secs(a.precheck_timeout.get()),
    };
    // The limit the choice between one run and several parts is made against: Pico's, unless
    // a test moves it.
    #[cfg(feature = "test-faults")]
    let choice_limit = crate::witness::faults::one_run_rows(&a.faults)?.unwrap_or(rows::LIMIT);
    #[cfg(not(feature = "test-faults"))]
    let choice_limit = rows::LIMIT;
    // `Some`: the proof is checked, and later proved, in several parts.
    let mut split_reason: Option<String> = None;
    // The run of the single-run guest in the emulator that counted its global rows: taken where
    // the estimate could not tell whether one run holds the proof.
    let mut counted: Option<onerun::Count> = None;
    // Why one run was not counted, for a dry run to say.
    let mut uncounted = String::new();
    let export_bytes = elements[2].len() as u64;
    let (exe, private) = (std::env::current_exe()?, out.private.clone());
    let total_threads = a.threads.map_or_else(
        || std::thread::available_parallelism().map_or(1, |n| n.get()),
        |n| n.get(),
    );
    let one_plan = rows::plan_emulations(total_threads, how.mem_gib, 1);
    let emulator = onerun::Emulator {
        exe: &exe,
        files: [&request_path, &guest_bin_path, &witness_path],
        private: &private,
        checker: a.checker,
        elf_path: a.elf.as_deref(),
        workers: Some(one_plan.workers),
        counters: one_plan.counters,
    };
    let mut spec_split: (
        Option<split::SpeculativeProfile>,
        Option<Result<split::Prepared<'_>>>,
    ) = (None, None);
    let mut prebuilt_prover: Option<Result<Prover>> = None;
    if a.skip_precheck {
        eprintln!("warning: --skip-precheck: going to the guest without the native check");
        uncounted = "--skip-precheck leaves no estimate to decide from".into();
    } else if a.split == Some(SplitMode::Always) {
        split_reason = Some("--split always".into());
    } else {
        eprintln!(
            "native precheck ({})",
            match a.checker {
                Checker::Nanoda => "nanoda, same checker as the guest",
                Checker::Both => "con-ron and nanoda, same checkers as the guest",
            }
        );
        let heap = heapsim::guest_heap_bytes(&elf)?;
        let expected = expected.as_ref().context("no expected statement")?;
        let limit = if a.ignore_heap_estimate { 0 } else { heap };
        let timeout = std::time::Duration::from_secs(a.precheck_timeout.get());
        // Where the proof is one run or nothing, what to do about a run that does not hold it:
        // `--split never` asks for one run, and `--checker both` has no way to several parts.
        let one_run_only = match a.split {
            Some(SplitMode::Never) => Some(NEVER_WAY_OUT),
            None => Some(BOTH_WAY_OUT),
            Some(_) => None,
        };
        #[cfg(feature = "test-faults")]
        let precheck_hang = std::env::var_os(precheck::HANG_VAR).is_some();
        #[cfg(not(feature = "test-faults"))]
        let precheck_hang = false;

        let can_speculate_split = !precheck_hang
            && a.split == Some(SplitMode::Auto)
            && rayon::current_num_threads() >= 4
            && (how.mem_gib == 0 || how.mem_gib >= 16);
        let can_prebuild_cpu_prover = !precheck_hang
            && !a.execute_only
            && !cfg!(feature = "cuda")
            && one_run_only.is_some()
            && !out.private("kept").exists()
            && rayon::current_num_threads() >= 4;

        let outcome = if can_speculate_split {
            use std::sync::{
                atomic::{AtomicBool, Ordering},
                Condvar, Mutex,
            };
            let leaf_elf = crate::vkey::Program::Leaf.embedded_elf().ok();
            let leaf_heap = if a.ignore_heap_estimate {
                0
            } else {
                heapsim::guest_heap_bytes(leaf_elf.unwrap_or(elf.as_slice()))?
            };
            let done_pair = (Mutex::new(false), Condvar::new());
            let cancel_spec = AtomicBool::new(false);
            std::thread::scope(|scope| -> Result<precheck::Outcome> {
                let spec_job = scope.spawn(|| {
                    let (lock, cvar) = &done_pair;
                    let guard = lock.lock().unwrap();
                    let (guard, _) = cvar
                        .wait_timeout_while(guard, std::time::Duration::from_millis(500), |done| {
                            !*done
                        })
                        .unwrap();
                    if *guard || cancel_spec.load(Ordering::Relaxed) {
                        return (None, None);
                    }
                    drop(guard);
                    let mut scratch_builder = tempfile::Builder::new();
                    scratch_builder.prefix(layout::PROFILE_STAGING);
                    #[cfg(unix)]
                    {
                        use std::os::unix::fs::PermissionsExt;
                        scratch_builder.permissions(std::fs::Permissions::from_mode(0o700));
                    }
                    let Ok(scratch) = scratch_builder.tempdir_in(&out.private) else {
                        return (None, None);
                    };
                    let prof_path = scratch.path().join("profile.txt");
                    let log_path = scratch.path().join("profile.log");
                    let (prof_opt, prep) = std::thread::scope(|inner| {
                        let p_job = inner.spawn(|| {
                            crate::profile::run_cancellable(
                                precheck::Input {
                                    export: &guest_bin_path,
                                    request: &request_path,
                                    witness: &witness_path,
                                },
                                &prof_path,
                                &log_path,
                                timeout,
                                leaf_heap,
                                &cancel_spec,
                            )
                        });
                        let s_job = inner.spawn(|| {
                            if cancel_spec.load(Ordering::Relaxed) {
                                return None;
                            }
                            Some(split::Prepared::build(
                                &guest_export,
                                &tree,
                                &request.target,
                            ))
                        });
                        (p_job.join().unwrap(), s_job.join().unwrap())
                    });
                    if cancel_spec.load(Ordering::Relaxed) {
                        return (None, None);
                    }
                    let spec_prof = prof_opt.map(|result| split::SpeculativeProfile {
                        _scratch: scratch,
                        profile_path: prof_path,
                        log_path,
                        result,
                    });
                    (spec_prof, prep)
                });

                let pre_res = precheck::run(
                    precheck::Input {
                        export: &guest_bin_path,
                        request: &request_path,
                        witness: &witness_path,
                    },
                    expected,
                    limit,
                    a.checker,
                    &out.private("precheck.log"),
                    timeout,
                );
                // Fast cancellation if precheck errored; if Passed, wait until row band is checked
                // below before deciding whether to keep or cancel the speculative profile.
                if pre_res.is_err() {
                    cancel_spec.store(true, Ordering::Relaxed);
                }
                {
                    let (lock, cvar) = &done_pair;
                    *lock.lock().unwrap() = true;
                    cvar.notify_all();
                }
                let outcome = match pre_res {
                    Ok(o) => o,
                    Err(e) => {
                        let _ = spec_job.join();
                        return Err(explain_refusal(e, &refused, false));
                    }
                };
                if matches!(outcome, precheck::Outcome::Passed(est) if {
                    let b = band_of(a.checker, &est, export_bytes, chunk_log2);
                    #[cfg(feature = "test-faults")]
                    let b = crate::witness::faults::one_run_band(&a.faults)
                        .ok()
                        .flatten()
                        .unwrap_or(b);
                    b.high <= choice_limit
                }) {
                    cancel_spec.store(true, Ordering::Relaxed);
                }
                spec_split = spec_job.join().unwrap();
                Ok(outcome)
            })?
        } else if can_prebuild_cpu_prover {
            let (pre_res, built_prover) = std::thread::scope(|scope| {
                let prover_job = scope.spawn(|| {
                    let mut b = Prover::builder(&elf)
                        .shipped_whitelist()
                        .chunk_size(1 << chunk_log2);
                    if let Some(n) = how.concurrency {
                        b = b.concurrency(n);
                    }
                    if let Some(n) = how.workers {
                        b = b.emulation_workers(n);
                    }
                    caught(|| b.build())
                });
                let pre = precheck::run(
                    precheck::Input {
                        export: &guest_bin_path,
                        request: &request_path,
                        witness: &witness_path,
                    },
                    expected,
                    limit,
                    a.checker,
                    &out.private("precheck.log"),
                    timeout,
                );
                (pre, prover_job.join().unwrap())
            });
            let outcome = pre_res.map_err(|e| explain_refusal(e, &refused, false))?;
            prebuilt_prover = Some(built_prover);
            outcome
        } else {
            precheck::run(
                precheck::Input {
                    export: &guest_bin_path,
                    request: &request_path,
                    witness: &witness_path,
                },
                expected,
                limit,
                a.checker,
                &out.private("precheck.log"),
                timeout,
            )
            .map_err(|e| explain_refusal(e, &refused, false))?
        };
        match outcome {
            precheck::Outcome::OutOfHeap => match a.split {
                Some(SplitMode::Never) => {
                    outcome.in_one_run(limit).refused_as(Kind::OneRunOnly)?;
                }
                None => {
                    return Err(Kind::OneRunOnly.of(anyhow::anyhow!(
                        "{}. {BOTH_WAY_OUT}",
                        precheck::OverHeap(limit)
                    )))
                }
                Some(_) => {
                    let reason = "one run would not fit the guest's heap";
                    eprintln!(
                        "choice: several parts, because {reason} (the check takes more than \
                         the {} MiB of the guest's heap)",
                        heap >> 20
                    );
                    split_reason = Some(reason.into());
                }
            },
            precheck::Outcome::Passed(estimate) => {
                report_estimate(
                    a.checker,
                    &estimate,
                    export_bytes,
                    heap,
                    chunk_log2,
                    !a.execute_only,
                    wrap.as_ref().map(wrap::Plan::system),
                );
                let band = band_of(a.checker, &estimate, export_bytes, chunk_log2);
                #[cfg(feature = "test-faults")]
                let band = crate::witness::faults::one_run_band(&a.faults)?.unwrap_or(band);
                // Counted for the chunk size and the memory tier the run would be proved with.
                let tier = planning_tier();
                // Where a split is excluded nothing is refused on an estimate: the count
                // decides there even when the low end of the band is over the limit.
                let rows = OneRunRows::settle(band, choice_limit, one_run_only.is_none(), || {
                    let log = private.join(onerun::LOG);
                    eprintln!("{}", counting(band, choice_limit, chunk_log2, tier, &log));
                    let run = onerun::Run {
                        input: &elements,
                        elf: &elf,
                        chunk_log2,
                        tier,
                    };
                    let count = emulator.count(&run, choice_limit)?;
                    let figures = (count.counted, count.complete);
                    counted = Some(count);
                    Ok(figures)
                })?;
                // Kept only as the run that will be proved or was the dry run.
                if !rows.fits(choice_limit) {
                    counted = None;
                }
                let said = rows.said(band, choice_limit);
                match one_run_only {
                    None => {
                        let heap = format!(
                            "guest heap {} of {} MiB",
                            estimate.heap_peak.div_ceil(1 << 20),
                            heap >> 20
                        );
                        eprintln!("{}", choice_line(&rows, band, choice_limit, &heap));
                        if !rows.fits(choice_limit) {
                            split_reason = Some(said.clone());
                        }
                    }
                    Some(way_out) => {
                        if !rows.fits(choice_limit) {
                            return Err(Kind::OneRunOnly.of(anyhow::anyhow!(
                                "one run does not hold this proof: {said}. {way_out}. Nothing \
                                 was proved"
                            )));
                        }
                        if matches!(rows, OneRunRows::Counted(_)) {
                            eprintln!("one run holds this proof: {said}");
                        }
                    }
                }
                if rows == OneRunRows::WithinByEstimate {
                    uncounted = said;
                }
            }
        }
    }
    if let Some(reason) = split_reason {
        // With `--split auto` only the precheck says that the proof takes several parts: said
        // here, before the leaves are checked and run in the emulator, which can take hours.
        not_with_a_split(elf_unused_by_a_split).with_context(|| several_parts(&reason))?;
        eprintln!("checking the proof in several parts: {reason}");
        let expected = expected.as_ref().context("no expected statement")?;
        let binary_len = elements[2].len() as u64;
        // Encoded unsplit input vectors are already on disk (`request.bin`, `guest-export.bin`,
        // `witness.bin`) and are never read in-memory again on the split path.
        drop(elements);
        #[cfg(feature = "test-faults")]
        let (cuts, corrupt_leaf, row_limit, by_lookups) = (
            crate::witness::faults::split_at(&a.faults)?,
            crate::witness::faults::leaf_witness_flip(&a.faults)?,
            crate::witness::faults::leaf_row_limit(&a.faults)?,
            !a.faults.iter().any(|f| f == "split-whole-reach:"),
        );
        #[cfg(not(feature = "test-faults"))]
        let (cuts, corrupt_leaf, row_limit, by_lookups) = (None, None, None, true);
        let split_proving_faults = if !a.execute_only {
            Some(split_faults(&a.faults)?)
        } else {
            None
        };
        // Every leaf's guest is run in the emulator, which counts its global rows exactly: in a
        // dry run to show them, and before the leaves are proved so that none is proved over
        // the limit of one proof. The leaf guest is the embedded one.
        let leaf_elf = crate::vkey::Program::Leaf.embedded_elf().ok();
        let split_dir = out.private("split");
        let can_stream_gpu_leaves = match &split_proving_faults {
            Some((_, unchecked)) => {
                !a.no_overlap
                    && !unchecked.own
                    && leaf_elf.is_some()
                    && !out.private(kept::DIR).exists()
            }
            None => false,
        };
        let (active_gpu_cards, raw_gpu_groups) = if can_stream_gpu_leaves {
            splitprove::streaming_cards_and_groups(a.gpu, total_threads)
        } else {
            (0, 0)
        };
        let overlap = plan_overlap_resources(
            total_threads,
            how.mem_gib,
            low_memory_host(),
            raw_gpu_groups,
            active_gpu_cards,
            a.no_overlap,
            splitprove::using_pretend_cards(),
        );
        if raw_gpu_groups > 0 && overlap.gpu_groups == 0 && !a.no_overlap {
            eprintln!(
                "note: host has {total_threads} thread(s) and {} GiB RAM, below the threshold \
                 to overlap GPU leaf proving with CPU row counting without contention; counting \
                 leaves first, then proving on GPU",
                how.mem_gib
            );
        }
        let split_plan = rows::plan_emulations(
            overlap.counting_threads,
            overlap.counting_mem_gib,
            split::MOST_LEAVES_AT_ONCE,
        );
        let jobs = (split_plan.at_once.get().saturating_mul(2))
            .max(overlap.counting_threads.min(split::MOST_SLICES_AT_ONCE))
            .min(overlap.counting_threads.max(1))
            .min(split::MOST_LEAVES_AT_ONCE);
        let emulated = match leaf_elf {
            Some(_) => {
                let (at_once, workers, counters) =
                    (split_plan.at_once, split_plan.workers, split_plan.counters);
                let tier = planning_tier();
                eprintln!(
                    "each leaf's guest is run in the emulator, for its exact count of global \
                     rows on GPU cards of the {} GB tier (PICO_GPU_MEM={}gb counts for {}): \
                     {at_once} at a time, {workers} replay worker(s) and {counters} row \
                     counter(s) each",
                    crate::leaf::tier_gb(tier),
                    crate::leaf::tier_gb(other_tier(tier)),
                    match tier {
                        GpuMemoryTier::Tier32GB => "cards under 30 GiB",
                        GpuMemoryTier::Tier24GB => "cards of 30 GiB or more",
                    }
                );
                Some(
                    crate::leaf::Emulated::new(
                        std::env::current_exe()?,
                        split_dir.clone(),
                        chunk_log2,
                        counters,
                        at_once,
                        tier,
                    )
                    .with_workers(workers),
                )
            }
            None => {
                eprintln!(
                    "the leaf guest is not built into this pico-lean: no leaf is run in the \
                     emulator, and the global rows of the leaves stay estimates"
                );
                None
            }
        };
        let mut streaming_leaves = if overlap.gpu_groups > 0 {
            let (_, unchecked) = split_proving_faults
                .as_ref()
                .expect("set when gpu_groups > 0");
            splitprove::StreamingLeafProver::new(
                a.out.clone(),
                split_dir.clone(),
                how.split(*unchecked),
                overlap.gpu_threads_total,
            )
        } else {
            None
        };
        let on_counting_start = streaming_leaves
            .as_ref()
            .map(|s| move |planned: usize| s.warm(planned));
        let on_ready_leaf = streaming_leaves.as_ref().map(|s| {
            move |units: &std::ops::Range<usize>, counted: &crate::leaf::Counted| {
                s.submit(units, counted)
            }
        });
        let split_res = split::run(
            &split::RunArgs {
                dir: &split_dir,
                export_bin: &guest_bin_path,
                request_bin: &request_path,
                witness_bin: &witness_path,
                guest_export: &guest_export,
                binary_len,
                tree: &tree,
                request: &request,
                expected,
                // The leaf guest's own heap; without its ELF, that of the unsplit guest, which is
                // linked the same way.
                guest_heap: heapsim::guest_heap_bytes(leaf_elf.unwrap_or(elf.as_slice()))?,
                enforce_heap: !a.ignore_heap_estimate,
                cycles: a.split_cycles.map(|n| n.get()),
                heap_mib: a.split_heap_mib.map(|n| n.get()),
                chunk_log2,
                limit: std::time::Duration::from_secs(a.precheck_timeout.get()),
                jobs,
                by_lookups,
                counter: emulated.as_ref().map(|e| e as &dyn crate::leaf::Counter),
                on_counting_start: on_counting_start
                    .as_ref()
                    .map(|f| f as split::OnCountingStart<'_>),
                on_ready_leaf: on_ready_leaf.as_ref().map(|f| f as split::OnReadyLeaf<'_>),
                cuts,
                corrupt_leaf,
                row_limit,
            },
            spec_split.0.take(),
            spec_split.1.take(),
        );
        // Check `split::run` BEFORE taking any streaming GPU error: if `split::run` itself failed
        // (`plan.json` was not written), discard temporary `.part` files and explain the refusal.
        // If `split::run` succeeded (`plan.json` IS on disk), `commit_plan_and_finish` below
        // promotes every verified `.part` proof to `root.v3` before surfacing any GPU worker error
        // so `pico-lean prove-leaf <OUT> --gpu` can resume without re-counting or re-proving.
        let checked = match split_res {
            Ok(checked) => checked,
            Err(e) => {
                if let Some(mut s) = streaming_leaves.take() {
                    s.abort_before_plan();
                }
                return Err(explain_refusal(e, &refused, true));
            }
        };
        // Release split-planning structures (`guest_export`, `PublicEnvTree`, `LeafSlicer` arenas)
        // and trim trailing glibc heap pages before leaf/aggregator proving and optional gnark wrap.
        drop(emulated);
        drop(request);
        drop(guest_export);
        drop(tree);
        safety::trim_host_heap();
        let parts = checked.leaves.len();
        if !a.execute_only {
            // The proofs of a split: every leaf from the input its native check was given,
            // then the aggregator over the leaves' roots, read back from their files.
            let (root_faults, unchecked) =
                split_proving_faults.expect("resolved when !a.execute_only");
            let dir = split_dir;
            how.announce(true);
            let system = wrap.as_ref().map(wrap::Plan::system);
            warn_of_plonk_memory(system, how.mem_gib);
            // What releases the aggregator's proof if this run cannot: a `prove` is refused
            // over the leaf proofs it is about to make.
            let again = Again::Aggregate(aggregate_again(&a.out, system, a.gpu));
            let mut wrap = wrap;
            // Where the proving would start: an aggregator's proof that an earlier run kept.
            let of_the_split = expected.clone().with_split_checker();
            let asked = Proved::InSeveralParts;
            if let Some(vkey) = release_kept(&mut out, &of_the_split, asked, &mut wrap, &again)? {
                if let Some(mut s) = streaming_leaves.take() {
                    s.abort_before_plan();
                }
                split_lines(&out, &of_the_split, parts, &vkey);
                return Ok(());
            }
            eprintln!("{}", proving_plan(parts, &dir, &a.out, system, a.gpu));
            if let Some(mut s) = streaming_leaves.take() {
                s.commit_plan_and_finish(&checked)?;
            }
            let term = safety::Terminal::stderr()?;
            let settings = how.split(unchecked);
            let on_a_card = splitprove::card_of_the_aggregator();
            splitprove::prove_leaves(&checked, &dir, &settings, None, on_a_card.is_some(), &term)?;
            // The wrap, where one was asked for, is of the aggregator's proof: the leaves are
            // proved as they are without one.
            if let Some(card) = on_a_card {
                splitprove::aggregate_on_a_card(&a.out, &dir, &card, &settings, system, &a.faults)?;
                let finished = kept::load(&out)?
                    .filter(|finished| finished.proof.serves(system))
                    .context("the process that proved the aggregator kept no proof")?;
                return release_split(&mut out, finished, wrap, expected, parts, &again);
            }
            let given = splitprove::leaf_proofs(&checked, &dir, &settings, &root_faults, &term)?;
            let proof = splitprove::aggregate(&checked, &dir, &settings, given, &term, system)?;
            return finish_split(&mut out, proof, wrap, expected, parts, &again);
        }
        // `--execute-only`: every leaf's guest has run in the emulator where the leaf guest is
        // built in. The aggregator's guest is run where the proofs are made.
        let committed = checked.statement.encode();
        out.write_public(layout::COMMITTED, &committed)?;
        out.write_public(
            layout::STATEMENT_JSON,
            statement_text(&checked.statement, None)?,
        )?;
        out.publish(false)?;
        let emulated = checked
            .leaves
            .iter()
            .filter(|l| l.counted.is_some())
            .count();
        eprintln!(
            "the aggregator guest was not executed. To prove this split as it is stored: \
             `pico-lean prove-leaf {out_dir}{gpu}` (all leaves, or --leaf N for one), then \
             `pico-lean aggregate {out_dir}{gpu}`",
            out_dir = a.out.display(),
            gpu = if a.gpu { " --gpu" } else { "" }
        );
        println!(
            "checked in {parts} leaf run(s) and an aggregator run, natively ({} refused when \
             reduced; {emulated} leaf guest(s) run in the emulator): they accept a statement \
             for `{}`; matches the challenge's: {}",
            checked.refused_when_reduced().len(),
            checked.statement.target,
            committed == expected.clone().with_split_checker().encode()
        );
        return Ok(());
    }
    drop(spec_split);
    let mut stdin = Stdin::new();
    for e in &elements {
        stdin.write_bytes(e);
    }
    // Whitelist mode is mandatory: only its proofs verify outside this process. It also fixes the
    // stacked height, so concurrency and the chunk size are the memory knobs.
    let mut builder = Prover::builder(&elf)
        .shipped_whitelist()
        .chunk_size(1 << chunk_log2);
    if let Some(n) = how.concurrency {
        builder = builder.concurrency(n);
    }
    if let Some(n) = how.workers {
        builder = builder.emulation_workers(n);
    }
    how.announce(!a.execute_only);
    warn_of_plonk_memory(wrap.as_ref().map(wrap::Plan::system), how.mem_gib);
    let log = out.private("prove.log");
    let asked_as = Asked {
        checker: a.checker,
        skipped_precheck: a.skip_precheck,
    };

    if a.execute_only {
        let (cycles, chunks, committed_bytes) = match &counted {
            // The run in the emulator that counted the rows was this run: it is not run again.
            Some(count) => (
                count.counted.cycles.to_string(),
                count.counted.chunks.to_string(),
                count.committed.clone(),
            ),
            None => {
                eprintln!(
                    "executing the guest (no proof); guest output goes to {}",
                    log.display()
                );
                let execution = {
                    let _quiet = safety::Redirect::to_file(&log)?;
                    builder.execute_chunked(stdin)
                };
                let execution = execution.map_err(|e| guest_failed(e.into(), &log, asked_as))?;
                (
                    execution.cycles.to_string(),
                    execution.chunks.to_string(),
                    execution.committed_bytes,
                )
            }
        };
        eprintln!("executed: {cycles} cycle(s) in {chunks} chunk(s)");
        eprintln!(
            "{}",
            rows_of_a_dry_run(
                counted.as_ref().map(|count| &count.counted),
                &uncounted,
                choice_limit,
                chunk_log2
            )
        );
        if committed_bytes.is_empty() {
            // Its output is where its run wrote it: the count's log, or this run's.
            let log = match &counted {
                Some(_) => private.join(onerun::LOG),
                None => log,
            };
            let said = "the guest committed nothing".to_string();
            return Err(with_its_log(said, Kind::GuestOrProver, &log, asked_as));
        }
        out.write_public(layout::COMMITTED, &committed_bytes)?;
        let found = PublicStatement::decode(&committed_bytes)?;
        out.write_public(layout::STATEMENT_JSON, statement_text(&found, None)?)?;
        out.publish(false)?;
        let matches = expected.map_or("no challenge statement".to_string(), |e| {
            (committed_bytes == e.encode()).to_string()
        });
        println!(
            "executed: the guest committed a statement for `{}`; matches the challenge's: {matches}",
            found.target
        );
        return Ok(());
    }
    let expected = expected.context("no expected statement")?;
    let one_run_lines = |vkey: &str, out: &Layout| {
        println!("proved `{}`", a.theorem);
        println!("vkey: {vkey}");
        println!("public env root: {}", stmt::hex32(&env_root));
        println!(
            "hand to the verifier: {} (never {})",
            out.public.display(),
            out.private.display()
        );
    };
    // Where the proving would start: a proof of this statement by this guest that an earlier
    // run made and could not release is released, and nothing is proved.
    let mut wrap = wrap;
    let asked = Proved::InOneRun(&elf);
    if let Some(vkey) = release_kept(&mut out, &expected, asked, &mut wrap, &Again::SameCommand)? {
        one_run_lines(&vkey, &out);
        return Ok(());
    }

    let phase = if wrap.is_some() { "wrap" } else { "compress" };
    eprintln!(
        "keygen (whitelist mode), then proving to {phase}; guest output goes to {}",
        log.display()
    );
    if let Some(count) = &counted {
        // A proof is made on the count of a run that went to its end, and committed this.
        ensure!(
            count.complete && count.committed == expected.encode(),
            "in the emulator the guest committed a statement other than the challenge's; \
             nothing was proved"
        );
    }
    let mut prover = match prebuilt_prover {
        Some(res) => res.map_err(build_error)?,
        None => caught(|| builder.build()).map_err(build_error)?,
    };
    if counted.is_some() {
        // The cards that prove are known now. The count is this run's only if it was taken on
        // this input, with this program, at this chunk size and for their memory tier.
        let run = onerun::Run {
            input: &elements,
            elf: &elf,
            chunk_log2,
            tier: get_prover_hardware_config().tier(),
        };
        let held = match onerun::held(&private.join(onerun::COUNT), &run) {
            Ok(held) => held,
            Err(onerun::NotThisRuns::Tier { counted, proving }) => {
                eprintln!(
                    "the global rows of this run were counted for cards of the {} GB tier, \
                     and this machine proves at the {} GB tier: counting them again for it",
                    crate::leaf::tier_gb(counted),
                    crate::leaf::tier_gb(proving)
                );
                // Stopped once over the limit: its figure is then over it, and refused below.
                emulator.count(&run, choice_limit)?.counted
            }
            Err(other) => bail!("{other}. Nothing was proved"),
        };
        ensure!(
            held.rows <= choice_limit,
            "one run does not hold this proof on this machine's cards: counted for the {gb} \
             GB tier, its global rows come to {} units or more, over the {choice_limit} units \
             one proof holds. Set PICO_GPU_MEM={gb}gb and run again, so that the choice is \
             made for these cards. Nothing was proved",
            held.rows,
            gb = crate::leaf::tier_gb(held.tier)
        );
    }
    let vk_bundle = prover.vk_bundle()?;
    drop(elements);
    drop(request);
    drop(guest_export);
    drop(tree);
    let chunks = |proof: &pico_prover::Proof| {
        if let Some(n) = proof.chunk_count() {
            eprintln!("proved: {n} chunk proof(s)");
        }
    };

    // Pico v3.3 takes stdin in both entry points. Select one before running the guest.
    let (fresh, committed) = if let Some(wrap) = &wrap {
        let bundle = {
            let _quiet = safety::Redirect::to_file(&log)?;
            caught(|| prover.prove_evm(stdin))
        }
        .map_err(|e| guest_failed(e, &log, asked_as))?;
        drop(prover);
        safety::trim_host_heap();
        chunks(bundle.proof());
        let committed = bundle.proof().committed();
        (Fresh::Wrapped(Box::new(bundle), wrap.system()), committed)
    } else {
        let proof = {
            let _quiet = safety::Redirect::to_file(&log)?;
            caught(|| prover.prove_to(stdin, Phase::Compress))
        }
        .map_err(|e| guest_failed(e, &log, asked_as))?;
        drop(prover);
        safety::trim_host_heap();
        chunks(&proof);
        let committed = proof.committed();
        (Fresh::Compress(proof.export_compress_v5()?.0), committed)
    };
    // On disk before anything else is done with it.
    let finished = kept::save(&out, fresh, &vk_bundle, committed.as_bytes()).map_err(not_kept)?;
    let vkey = release(
        &mut out,
        finished,
        wrap,
        &expected,
        Proved::InOneRun(&elf),
        &Again::SameCommand,
    )?;
    one_run_lines(&vkey, &out);
    Ok(())
}

/// What stands before the refusal of `--elf`, which goes with one run only, when the tool has
/// just decided that this proof takes several parts. No way to one run is named: where one run
/// does not hold a proof, `--split never` refuses it too.
fn several_parts(reason: &str) -> String {
    format!("this proof takes several parts ({reason})")
}

/// What `prove` says before it proves a split: what it will make, where the leaf proofs are
/// kept, and how to go on after a stop. `wrap`: the gnark wrap asked for, which `aggregate`
/// has to be asked for again.
fn proving_plan(
    parts: usize,
    dir: &Path,
    out: &Path,
    wrap: Option<wrap::System>,
    gpu: bool,
) -> String {
    let (wrapped, again) = match wrap {
        Some(system) => (
            format!(", which gnark wraps ({})", system.name()),
            format!(" {} --keys <DIR>", system.flag()),
        ),
        None => Default::default(),
    };
    // A `cuda` build proves only with --gpu: a command without it would be refused.
    let gpu = if gpu { " --gpu" } else { "" };
    format!(
        "proving {parts} leaf proof(s), then the aggregator's over them{wrapped}. Each leaf's \
         proof is kept under {} (private, like the Lean proof: never share it). If this run \
         stops, `pico-lean prove-leaf {out}{gpu}` goes on with the leaves not yet proved, and \
         `pico-lean aggregate {out}{gpu}{again}` makes the proof from them",
        dir.display(),
        out = out.display()
    )
}

/// A fresh proof as the prover returns it: one run's and the aggregator's alike. It is put on
/// disk at once ([`kept::save`]) and released from there.
pub(crate) enum Fresh {
    /// A COMPRESS envelope.
    Compress(Vec<u8>),
    /// What a gnark wrap is made from, with the wrap that was asked for.
    Wrapped(Box<pico_prover::EvmBundle>, wrap::System),
}

/// Whose proof `release` is given, and with it the program the proof has to be of.
#[derive(Clone, Copy)]
enum Proved<'a> {
    /// The guest's, of a proof made in one run: the guest with this ELF.
    InOneRun(&'a [u8]),
    /// The aggregator's, of a proof made in several parts: the embedded aggregator.
    InSeveralParts,
}

impl Proved<'_> {
    /// The id of the program asked for. Computing the guest's takes seconds; the aggregator's
    /// is computed once per process.
    fn program_id(self) -> Result<String> {
        match self {
            Proved::InOneRun(elf) => vkey_of_elf(elf),
            Proved::InSeveralParts => {
                Program::Agg.embedded_elf()?;
                let id = crate::vkey::aggregator_vkey();
                Ok(id
                    .context("the embedded aggregator has no program id")?
                    .to_string())
            }
        }
    }
}

/// What releases a kept proof, for the sentence that follows a failed release.
enum Again {
    /// The command that made the proof, run again.
    SameCommand,
    /// This command: for a `prove` that made the proof in several parts, which is itself
    /// refused while the leaf proofs it made are stored.
    Aggregate(String),
}

/// `pico-lean aggregate` as it releases the aggregator's proof a `prove` kept. `wrap`: the wrap
/// asked for, which `aggregate` has to be asked for again.
fn aggregate_again(out: &Path, wrap: Option<wrap::System>, gpu: bool) -> String {
    format!(
        "`pico-lean aggregate {}{}{}`",
        out.display(),
        if gpu { " --gpu" } else { "" },
        wrap.map_or(String::new(), |system| format!(
            " {} --keys <DIR>",
            system.flag()
        ))
    )
}

/// The error of a release that failed once the proof existed: what failed, then where the proof
/// is and what releases it. `kept`: where it is kept; `None` for a proof that could not be put
/// on disk.
fn after_the_proof(e: anyhow::Error, kept: Option<&Path>, again: &Again) -> anyhow::Error {
    let Some(kept) = kept else {
        return not_kept(e);
    };
    let again = match again {
        Again::SameCommand => "the same command, run again,",
        Again::Aggregate(command) => command.as_str(),
    };
    Kind::ProofKept.of(anyhow::anyhow!(
        "{e:#}\nThe proof itself was made, and is kept in {} (private). Once the cause is \
         removed, {again} releases it without proving again. To prove anew instead, remove \
         that directory",
        kept.display()
    ))
}

/// The same for a proof that is on no disk.
fn not_kept(e: anyhow::Error) -> anyhow::Error {
    anyhow::anyhow!(
        "{e:#}\nThe proof itself was made, but could not be kept on disk: it is lost with this \
         run"
    )
}

/// The checks whose failure is a verdict on the proof itself, so that the same bytes would
/// fail them another time: the committed statement is the expected one, the aggregator's proof
/// is of the embedded aggregator, and a COMPRESS proof verifies. Returns the program id a
/// verifier pins.
///
/// The bundle of a proof made in one run comes from the prover of the guest that was run, or,
/// for a kept proof, was held to that guest's id when the proof was found
/// ([`not_what_is_asked`]). The input of a wrap is not looked at here: gnark's proof from it is
/// checked against the id and the committed bytes when it is made.
fn verdict(
    finished: &kept::Finished,
    expected: &PublicStatement,
    proved: Proved,
) -> Result<String> {
    let who = match proved {
        Proved::InOneRun(_) => "guest",
        Proved::InSeveralParts => "aggregator",
    };
    ensure!(
        finished.committed == expected.encode(),
        "the {who} committed a statement other than the challenge's; no public files written"
    );
    let vkey = vkey_of_bundle(&finished.vk_bundle)?;
    if let Proved::InSeveralParts = proved {
        // The id a verifier is told to pin is the embedded aggregator's.
        ensure!(
            vkey == proved.program_id()?,
            "the proof names another program than the embedded aggregator; no public files \
             written"
        );
    }
    if let kept::Proof::Compress(envelope) = &finished.proof {
        pico_verifier::verify_compress(&finished.vk_bundle, envelope, &finished.committed)
            .map_err(|e| anyhow::anyhow!("the proof does not verify: {e}"))?;
    }
    Ok(vkey)
}

/// The last step of every proving run: the finished proof is held to the expected statement
/// and the program asked for, wrapped by gnark where a wrap was asked for, checked as a
/// verifier will check it, and written with its statement into a `public/` that holds exactly
/// these files. Returns the program id a verifier pins.
///
/// One function for a proof made in one run and for the aggregator's proof, for the run that
/// made the proof and for a later run that found it kept: what is handed over, and what is
/// checked before it is, does not depend on how or when the proof was made.
///
/// A failure of the checks on the proof itself removes what was kept of it: nothing would
/// release it. Any other failure leaves it, and says where it is and what releases it.
fn release(
    out: &mut Layout,
    finished: kept::Finished,
    wrap: Option<wrap::Plan>,
    expected: &PublicStatement,
    proved: Proved,
    again: &Again,
) -> Result<String> {
    let vkey = match verdict(&finished, expected, proved) {
        Ok(vkey) => vkey,
        Err(e) => {
            kept::remove(out);
            return Err(e);
        }
    };
    match hand_over(out, &finished, wrap, &vkey, expected) {
        Ok(()) => {
            kept::remove(out);
            Ok(vkey)
        }
        Err(e) => Err(after_the_proof(e, finished.kept.as_deref(), again)),
    }
}

/// Write a proof that passed [`verdict`] into `public/`, with its statement: through gnark
/// where it is the input of a wrap.
fn hand_over(
    out: &mut Layout,
    finished: &kept::Finished,
    wrap: Option<wrap::Plan>,
    vkey: &str,
    expected: &PublicStatement,
) -> Result<()> {
    #[cfg(feature = "test-faults")]
    ensure!(
        std::env::var_os(kept::FAIL_VAR).is_none(),
        "test fault: the finished proof is not written into `{}`",
        out.public.display()
    );
    match (&finished.proof, wrap) {
        (kept::Proof::WrapInput(input), Some(wrap)) => {
            let proof_file = wrap.system().proof_file();
            // Return freed prover and EvmBundle heap arenas to the OS before spawning pico-gnark.
            safety::trim_host_heap();
            // gnark's proof is checked there against the id and the committed bytes.
            let data = wrap.prove(input, out, vkey, &finished.committed)?;
            out.write_public(proof_file, data)?;
        }
        (kept::Proof::Compress(envelope), None) => {
            out.write_public(layout::PROOF, envelope)?;
            out.write_public(layout::BUNDLE, &finished.vk_bundle)?;
        }
        (proof, wrap) => bail!(
            "{} cannot be released as {}",
            proof.kind(),
            match wrap {
                Some(wrap) => format!("a {} wrap", wrap.system().name()),
                None => "a COMPRESS proof".to_string(),
            }
        ),
    }
    out.write_public(layout::COMMITTED, &finished.committed)?;
    out.write_public(
        layout::STATEMENT_JSON,
        statement_text(expected, Some(vkey))?,
    )?;
    // The files are in a directory of this run's own, which is now moved into place as
    // `public/` and checked there: code that is not this tool's has run on this machine since
    // the start, such as the Challenge's when it was built. The proof was verified above, or
    // by gnark.
    out.publish(true)
}

/// Where a run would start proving: the proof an earlier run made and kept, if it is a proof of
/// exactly what is asked now, is released, and the run proves nothing. `Some`: it was, with the
/// program id a verifier pins.
///
/// "Exactly what is asked now": the kind of proof this run releases (COMPRESS, or the input of
/// a wrap, which serves either wrap), the statement expected now, the program asked for now,
/// and for a COMPRESS proof that it verifies. Nothing kept is trusted for being there. What is
/// kept and is not that is removed, with a line that says why, and the run proves as usual.
/// One line says which of the two happened, so that nobody wonders why a run took seconds.
fn release_kept(
    out: &mut Layout,
    expected: &PublicStatement,
    proved: Proved,
    wrap: &mut Option<wrap::Plan>,
    again: &Again,
) -> Result<Option<String>> {
    let system = wrap.as_ref().map(wrap::Plan::system);
    let kept = Kept::look(out, expected, proved, system)?;
    kept.release(out, expected, proved, wrap, again)
}

/// What an earlier run kept under `private/release`, held to what is asked now.
enum Kept {
    Nothing,
    /// A proof of exactly what is asked now ([`release_kept`]).
    Serves(Box<kept::Finished>),
    /// Something else, with what it is.
    Unusable(String),
}

impl Kept {
    /// Look at what is kept, and change nothing: `aggregate` asks before it takes `public/`
    /// over whether it will need the leaf proofs.
    fn look(
        out: &Layout,
        expected: &PublicStatement,
        proved: Proved,
        wrap: Option<wrap::System>,
    ) -> Result<Self> {
        let finished = match kept::load(out) {
            Ok(None) => return Ok(Self::Nothing),
            Ok(Some(finished)) => finished,
            Err(e) => {
                let why = format!("is not a proof as this pico-lean keeps one ({e:#})");
                return Ok(Self::Unusable(why));
            }
        };
        Ok(
            match not_what_is_asked(&finished, expected, proved, wrap)? {
                Some(why) => Self::Unusable(why),
                None => Self::Serves(Box::new(finished)),
            },
        )
    }

    /// The second half of [`release_kept`], where the run would start proving: release the
    /// proof that serves, or remove what does not.
    fn release(
        self,
        out: &mut Layout,
        expected: &PublicStatement,
        proved: Proved,
        wrap: &mut Option<wrap::Plan>,
        again: &Again,
    ) -> Result<Option<String>> {
        let dir = out.private(kept::DIR);
        let finished = match self {
            Self::Nothing => return Ok(None),
            Self::Unusable(why) => {
                eprintln!(
                    "kept proof: what an earlier run kept in {} {why}; it is removed and the \
                     proof is made again",
                    dir.display()
                );
                kept::remove(out);
                return Ok(None);
            }
            Self::Serves(finished) => *finished,
        };
        let system = wrap.as_ref().map(wrap::Plan::system);
        eprintln!("{}", kept_line(&finished, &dir, system));
        release(out, finished, wrap.take(), expected, proved, again).map(Some)
    }
}

/// The line of a run that releases a kept proof instead of proving. `wrap`: the wrap this run
/// is asked for. The input of a wrap serves either wrap, so the line names the one it was made
/// for and the one it is given now.
fn kept_line(finished: &kept::Finished, dir: &Path, wrap: Option<wrap::System>) -> String {
    match (&finished.proof, wrap) {
        (kept::Proof::WrapInput(_), Some(now)) => format!(
            "kept proof: the input of a gnark wrap for this statement, made by an earlier run{}, \
             is in {}; it is wrapped with {} and released without proving again",
            finished
                .wrap_asked
                .as_ref()
                .map_or(String::new(), |flag| format!(" with {flag}")),
            dir.display(),
            now.flag()
        ),
        _ => format!(
            "kept proof: a proof of this statement made by an earlier run is in {}; it verifies \
             and is released without proving again",
            dir.display()
        ),
    }
}

/// Why a kept proof is not a proof of what is asked now; `None` if it is.
fn not_what_is_asked(
    finished: &kept::Finished,
    expected: &PublicStatement,
    proved: Proved,
    wrap: Option<wrap::System>,
) -> Result<Option<String>> {
    if !finished.proof.serves(wrap) {
        let asked = match wrap {
            Some(system) => format!("a {} wrap", system.name()),
            None => "a COMPRESS proof".to_string(),
        };
        return Ok(Some(format!(
            "is {}, and this run is asked for {asked}",
            finished.proof.kind()
        )));
    }
    if finished.committed != expected.encode() {
        return Ok(Some("is for another statement".into()));
    }
    // Computing the id asked for takes seconds: only for a proof of this statement.
    if vkey_of_bundle(&finished.vk_bundle).ok() != Some(proved.program_id()?) {
        return Ok(Some("is a proof of another program".into()));
    }
    if let kept::Proof::Compress(envelope) = &finished.proof {
        let verified =
            pico_verifier::verify_compress(&finished.vk_bundle, envelope, &finished.committed);
        if let Err(e) = verified {
            return Ok(Some(format!("does not verify ({e})")));
        }
    }
    Ok(None)
}

/// A fresh proof made in several parts, by this process: put on disk and released.
fn finish_split(
    out: &mut Layout,
    proof: AggregatorProof,
    wrap: Option<wrap::Plan>,
    expected: &PublicStatement,
    parts: usize,
    again: &Again,
) -> Result<()> {
    let finished =
        kept::save(out, proof.fresh, &proof.vk_bundle, &proof.committed).map_err(not_kept)?;
    release_split(out, finished, wrap, expected, parts, again)
}

/// Release the aggregator's proof, as one run's is, then print the last lines of `prove`.
fn release_split(
    out: &mut Layout,
    finished: kept::Finished,
    wrap: Option<wrap::Plan>,
    expected: &PublicStatement,
    parts: usize,
    again: &Again,
) -> Result<()> {
    // The aggregator commits the single run's statement under the split checker's identity.
    let expected = &expected.clone().with_split_checker();
    let asked = Proved::InSeveralParts;
    let vkey = release(out, finished, wrap, expected, asked, again)?;
    split_lines(out, expected, parts, &vkey);
    Ok(())
}

/// The last lines of a run that released a proof made in several parts.
fn split_lines(out: &Layout, expected: &PublicStatement, parts: usize, vkey: &str) {
    println!(
        "proved `{}` in {parts} leaf proof(s) and an aggregator proof",
        expected.target
    );
    println!("vkey: {vkey}");
    println!(
        "this proof is made in several parts: its vkey is the aggregator program's (`pico-lean \
         vkey --program agg`), not the single-run guest's"
    );
    println!(
        "public env root: {}",
        stmt::hex32(&expected.public_env_root)
    );
    println!(
        "hand to the verifier: {} (never {})",
        out.public.display(),
        out.private.display()
    );
}

/// Make `private/` readable by its owner only, as `prove` creates it.
fn close_private(private: &Path) -> Result<()> {
    #[cfg(unix)]
    if private.is_dir() {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(private, std::fs::Permissions::from_mode(0o700))
            .with_context(|| format!("cannot close `{}` to other users", private.display()))?;
    }
    Ok(())
}

/// What `prove-leaf` and `aggregate` are given: the `--out` directory of a `prove --split` run
/// and how to prove.
pub struct StoredArgs {
    pub out: PathBuf,
    pub gpu: bool,
    pub concurrency: Option<std::num::NonZeroUsize>,
    pub emulation_workers: Option<std::num::NonZeroUsize>,
    pub chunk_size_log2: Option<u8>,
    pub faults: Vec<String>,
}

impl StoredArgs {
    /// The checked split stored under `<out>/private/split`, and how to prove.
    fn open(&self) -> Result<(Layout, PathBuf, split::Checked, How)> {
        setup(self.gpu)?;
        self.load()
    }

    /// [`Self::open`] after `setup`, for a command that has something to do between the two.
    fn load(&self) -> Result<(Layout, PathBuf, split::Checked, How)> {
        let how = How::resolve(
            self.gpu,
            self.concurrency,
            self.emulation_workers,
            self.chunk_size_log2,
            planned_chunk_log2(&Layout::new(&self.out).private("split")),
        )?;
        let out = Layout::new(&self.out);
        let dir = out.private("split");
        // Proofs and logs are written under `private/`, which here may be a copy from another
        // machine, with the mode it was copied with.
        close_private(&out.private)?;
        let checked = split::load(&dir, how.chunk_log2)?;
        eprintln!("{}", stored_for(&checked.statement));
        Ok((out, dir, checked, how))
    }
}

/// What `prove-leaf` and `aggregate` say of the split they work on, before anything else: the
/// theorem and the digest of its statement. They have no Challenge to hold it to, and may run
/// where there is no project: the line is what the prover compares with the Challenge.
fn stored_for(statement: &PublicStatement) -> String {
    format!(
        "the split stored here is for `{target}`, statement digest {}. `pico-lean statement \
         <Challenge> --theorem {target}` prints the digest of the Challenge as it is now",
        stmt::hex32(&statement.statement_digest),
        target = statement.target
    )
}

/// Host RAM reserved per active `<= 4`-GPU streaming leaf-prover worker process, in GiB, by Pico's
/// host-memory tier ([`low_memory_host`]), which sets how much memory such a process pins and keeps
/// for its emulators. The value is a worker's peak plus a tenth, rounded up to a multiple of 8. On
/// four cards, over leaves of about 1,060 chunks, the kernel's `VmHWM` of a worker is 72.4 GiB on a
/// host of 500 GB or more (15 leaves), and 41.5 GiB below (30 leaves).
fn gpu_worker_group_gib(low_memory: bool) -> u64 {
    if low_memory {
        48
    } else {
        80
    }
}
/// Minimum host RAM headroom beyond the workers' ([`gpu_worker_group_gib`]) required before
/// overlapping GPU leaf proving with CPU row counting: room for at least two 4-worker emulations
/// (`2 * 11 GiB = 22 GiB`) plus OS / parent buffers (`10 GiB` = `32 GiB`). Below this threshold
/// (in the low tier `< 80 GiB` for 1 GPU group and `< 128 GiB` for 2; in the high one, which
/// `PICO_HOST_MEM=high` can set on any host, `< 112 GiB` and `< 192 GiB`), `prove` falls back to
/// sequential `count -> prove_leaves` so low-RAM hosts never stack prover and emulator memory
/// peaks.
const MIN_OVERLAP_COUNTING_HEADROOM_GIB: u64 = 2 * rows::emulation_gib(4) + 10;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct OverlapBudget {
    gpu_groups: usize,
    gpu_threads_total: usize,
    counting_threads: usize,
    counting_mem_gib: u64,
}

fn plan_overlap_resources(
    total_threads: usize,
    mem_gib: u64,
    low_memory: bool,
    raw_gpu_groups: usize,
    active_cards: usize,
    no_overlap: bool,
    pretend_cards: bool,
) -> OverlapBudget {
    let total_threads = total_threads.max(1);
    if no_overlap || raw_gpu_groups == 0 {
        return OverlapBudget {
            gpu_groups: 0,
            gpu_threads_total: 0,
            counting_threads: total_threads,
            counting_mem_gib: mem_gib,
        };
    }
    let active_cards = active_cards.max(raw_gpu_groups);
    let min_threads = 10 + 6 * raw_gpu_groups;
    let reserved_gib = (raw_gpu_groups as u64) * gpu_worker_group_gib(low_memory);
    let min_mem_gib = reserved_gib + MIN_OVERLAP_COUNTING_HEADROOM_GIB;
    if !pretend_cards && (total_threads < min_threads || (mem_gib > 0 && mem_gib < min_mem_gib)) {
        return OverlapBudget {
            gpu_groups: 0,
            gpu_threads_total: 0,
            counting_threads: total_threads,
            counting_mem_gib: mem_gib,
        };
    }
    // Scale CPU trace-preparation threads with the number of cards each worker drives (~10-11
    // threads per GPU card, up to 24 for a 1-GPU worker and up to 44 for a 4-GPU worker) so
    // persistent multi-GPU streaming workers are not starved during the long post-counting GPU
    // tail, while keeping a third of host threads free for Stage B CPU row counting.
    let cards_per_group = active_cards.div_ceil(raw_gpu_groups).max(1);
    let max_per_group = (11 * cards_per_group).clamp(24, 44);
    let per_group = (total_threads * cards_per_group / (2 * raw_gpu_groups + active_cards).max(3))
        .clamp(2, max_per_group);
    let gpu_threads_total =
        (per_group * raw_gpu_groups).min(total_threads.saturating_sub(2).max(1));
    let counting_threads = total_threads.saturating_sub(gpu_threads_total).max(2);
    let counting_mem_gib = if mem_gib == 0 {
        0
    } else if mem_gib > reserved_gib + rows::BASE_EMULATION_GIB {
        mem_gib - reserved_gib
    } else {
        rows::BASE_EMULATION_GIB
    };
    OverlapBudget {
        gpu_groups: raw_gpu_groups,
        gpu_threads_total,
        counting_threads,
        counting_mem_gib,
    }
}

/// The chunk size a stored split was planned at, from its plan. `None` where the plan does not
/// say, or names a size this pico-lean does not prove at.
pub(crate) fn planned_chunk_log2(dir: &Path) -> Option<u8> {
    let plan = std::fs::read(dir.join(split::PLAN)).ok()?;
    let plan: serde_json::Value = serde_json::from_slice(&plan).ok()?;
    u8::try_from(plan["chunk_log2"].as_u64()?)
        .ok()
        .filter(|log2| (22..=23).contains(log2))
}

/// `pico-lean __prove-leaf-stream`: persistent streaming card worker spawned during `prove --split`
/// to prove counted leaves into temporary `.part` files while CPU leaf counting is still running.
pub fn prove_leaf_stream_cmd(a: StoredArgs, worker_index: usize) -> Result<()> {
    setup(a.gpu)?;
    let (_, unchecked) = split_faults(&a.faults)?;
    let out = Layout::new(&a.out);
    let dir = out.private("split");
    close_private(&out.private)?;
    let how = How::resolve(
        a.gpu,
        a.concurrency,
        a.emulation_workers,
        a.chunk_size_log2,
        planned_chunk_log2(&dir),
    )?;
    let settings = how.split(unchecked);
    splitprove::prove_leaf_stream_child(&dir, &settings, worker_index)
}

/// `pico-lean __aggregate`, the child of `prove` on one card (`splitprove::aggregate_on_a_card`):
/// prove the aggregator of the split stored under `<out>` over its leaf proofs, and keep the proof
/// under `private/release/`, where the `prove` that waits finds it, checks it and releases it.
/// `wrap`: the wrap the kept proof is to be the input of.
pub fn aggregate_child_cmd(a: StoredArgs, wrap: Option<wrap::System>) -> Result<()> {
    setup(a.gpu)?;
    let (root_faults, unchecked) = split_faults(&a.faults)?;
    let out = Layout::new(&a.out);
    let dir = out.private("split");
    let how = How::resolve(
        a.gpu,
        a.concurrency,
        a.emulation_workers,
        a.chunk_size_log2,
        planned_chunk_log2(&dir),
    )?;
    let checked = split::load(&dir, how.chunk_log2)?;
    let settings = how.split(unchecked);
    let term = safety::Terminal::stderr()?;
    let given = splitprove::leaf_proofs(&checked, &dir, &settings, &root_faults, &term)?;
    let proof = splitprove::aggregate(&checked, &dir, &settings, given, &term, wrap)?;
    // The `prove` that waits has the proof from the disk alone.
    kept::keep(&out, proof.fresh, &proof.vk_bundle, &proof.committed).map_err(|e| {
        anyhow::anyhow!(
            "the aggregator's proof was made and could not be kept on disk ({e:#}): it is lost with \
             this run. The leaf proofs are kept: once that is remedied, such as by making room, {} \
             makes the proof again from them",
            aggregate_again(&a.out, wrap, a.gpu)
        )
    })
}

/// `pico-lean prove-leaf`: prove leaves of a checked split from their stored inputs, each to
/// its root, kept in the leaf's directory. `leaves` counts from 1; empty is every leaf. A leaf
/// that already has its proof is skipped, so the command can be run again after it was stopped.
pub fn prove_leaves_cmd(
    a: StoredArgs,
    leaves: &[std::num::NonZeroUsize],
    execute_only: bool,
    uncounted: bool,
) -> Result<()> {
    let (_, dir, checked, how) = a.open()?;
    let (_, unchecked) = split_faults(&a.faults)?;
    how.announce(!execute_only);
    let only: Vec<usize> = leaves.iter().map(|n| n.get()).collect();
    let term = safety::Terminal::stderr()?;
    let settings = splitprove::Settings {
        uncounted,
        ..how.split(unchecked)
    };
    if execute_only {
        return splitprove::count_leaves(
            &checked,
            &dir,
            &settings,
            (!only.is_empty()).then_some(&only[..]),
            &term,
        );
    }
    splitprove::prove_leaves(
        &checked,
        &dir,
        &settings,
        (!only.is_empty()).then_some(&only[..]),
        false,
        &term,
    )?;
    if splitprove::is_card_worker() {
        return Ok(());
    }
    let parts = checked.leaves.len();
    // Counted by looking at each: a file of that name is not yet a leaf's proof.
    let proved = splitprove::proved_leaves(&checked, &dir, &term)?;
    println!(
        "{proved} of {parts} leaf proof(s) are in {} (private){}",
        dir.display(),
        if proved == parts {
            format!(
                ": `pico-lean aggregate {}{}` makes the proof",
                a.out.display(),
                if a.gpu { " --gpu" } else { "" }
            )
        } else {
            String::new()
        }
    );
    Ok(())
}

/// `pico-lean aggregate`: prove the aggregator of a checked split over the stored leaf proofs,
/// and write `public/`.
///
/// `wrap`: the gnark wrap of the aggregator's proof, as `prove` takes it for the proof it makes.
pub fn aggregate_cmd(a: StoredArgs, wrap: Option<wrap::Options>) -> Result<()> {
    let out = Layout::new(&a.out);
    let mut public = Public::default();
    aggregate_stored(a, wrap, &mut public).map_err(|e| public.said_with(e, &out))
}

/// What `aggregate` says of files in `public/` that are not a proof's.
const AGGREGATE_WAY_OUT: &str = "move them out of it before `aggregate`";

fn aggregate_stored(a: StoredArgs, wrap: Option<wrap::Options>, public: &mut Public) -> Result<()> {
    let (root_faults, unchecked) = split_faults(&a.faults)?;
    // What refuses the run from its flags, its environment and its build alone comes first,
    // such as a `cuda` build without --gpu, or a build without the aggregator program: such a
    // run touches nothing.
    setup(a.gpu)?;
    Program::Agg.embedded_elf().refused_as(Kind::Usage)?;
    // So does what else the run is refused for before it proves: what `public/` holds, a
    // stored split that is not there or not whole, what a wrap's `prepare` checks of its keys
    // and its backend, and the leaf proofs. A directory without a stored split is not what
    // `aggregate` is for, and is left as it is.
    let found = Layout::new(&a.out);
    if found.private("split").join(split::PLAN).is_file() {
        found.make()?;
        found.require_own_public_or(AGGREGATE_WAY_OUT)?;
    }
    let (mut out, dir, checked, how) = a.load()?;
    let mut wrap = wrap
        .map(|options| options.prepare(&out.public))
        .transpose()?;
    // An aggregator's proof that an earlier run kept is released without the leaf proofs, if
    // it is a proof of what is asked now: held to the statement of the stored split as this
    // run holds its own, here, so that the run knows whether it needs the leaf proofs. Where
    // it does, they are read, and held against what the aggregator will claim for them.
    let (again, asked) = (Again::SameCommand, Proved::InSeveralParts);
    let system = wrap.as_ref().map(wrap::Plan::system);
    let kept = Kept::look(&out, &checked.statement, asked, system)?;
    let term = safety::Terminal::stderr()?;
    let settings = how.split(unchecked);
    let given = match &kept {
        Kept::Serves(_) => None,
        Kept::Nothing | Kept::Unusable(_) => Some(splitprove::leaf_proofs(
            &checked,
            &dir,
            &settings,
            &root_faults,
            &term,
        )?),
    };
    // Then `public/`, as `prove` starts on it: a proof an earlier run left there is moved
    // under `private/`, with a line, and a dry run's files are removed. So a run that fails
    // from here on leaves no proof that looks like its own, and a finished one no mixture of
    // two runs' files.
    public.take_over(&out)?;
    out.require_empty_public_or(AGGREGATE_WAY_OUT)?;
    how.announce(true);
    warn_of_plonk_memory(system, how.mem_gib);
    let parts = checked.leaves.len();
    // Where the proving would start: the kept proof is released, or what is kept and does
    // not serve is removed.
    if let Some(vkey) = kept.release(&mut out, &checked.statement, asked, &mut wrap, &again)? {
        split_lines(&out, &checked.statement, parts, &vkey);
        return Ok(());
    }
    let given = given.context("the leaf proofs were not read")?;
    let proof = splitprove::aggregate(&checked, &dir, &settings, given, &term, system)?;
    finish_split(&mut out, proof, wrap, &checked.statement, parts, &again)
}

/// Print what the precheck predicts the guest will cost, before the long run.
fn report_estimate(
    checker: Checker,
    e: &precheck::Estimate,
    export_bytes: u64,
    heap: u64,
    chunk_log2: u8,
    proving: bool,
    wrap: Option<wrap::System>,
) {
    let cycles = predicted_cycles_for(checker, e, export_bytes);
    let chunks = cycles.div_ceil(cycles_per_chunk(chunk_log2)).max(1);
    eprintln!(
        "estimate: guest heap {} of {} MiB; about {} cycles, {chunks} chunk(s)",
        e.heap_peak.div_ceil(1 << 20),
        heap >> 20,
        millions(cycles),
    );
    if proving {
        eprintln!(
            "estimate: proving takes roughly {} on one GPU, {} on a 124-core CPU host at \
             concurrency 4",
            minutes(GPU_SETUP_MS + chunks * GPU_MS_PER_CHUNK),
            minutes(CPU_SETUP_MS + chunks * CPU_MS_PER_CHUNK)
        );
        if let Some(system) = wrap {
            let ms = match system {
                wrap::System::Groth16 => GROTH16_WRAP_MS,
                wrap::System::Plonk => PLONK_WRAP_MS,
            };
            eprintln!(
                "estimate: plus about {} for the {} wrap",
                minutes(ms),
                system.name()
            );
        }
    }
}

/// A chunk, as `executed: ... chunk(s)` counts them, ends after about this many cycles: 8M at
/// 2^23; 2^22 makes 1.7x as many chunks, not 2x (42 vs 25 on one 197M-cycle guest).
pub(crate) fn cycles_per_chunk(chunk_log2: u8) -> u64 {
    if chunk_log2 <= 22 {
        4_700_000
    } else {
        8_000_000
    }
}
/// Rough proving times, fitted to the README's cost table at 2^23 chunks: one RTX 5090 32 GB, and
/// a 124-core CPU host at concurrency 4. Lower concurrency is slower; 2^22 is not timed.
const GPU_SETUP_MS: u64 = 30_000;
const GPU_MS_PER_CHUNK: u64 = 1_200;
const CPU_SETUP_MS: u64 = 700_000;
const CPU_MS_PER_CHUNK: u64 = 20_000;
/// The Pico wrap phases plus gnark proving with existing keys, on a CPU host.
const GROTH16_WRAP_MS: u64 = 120_000;
/// The same for PLONK, whose gnark prover takes about a minute and a half and reads a larger key.
const PLONK_WRAP_MS: u64 = 240_000;

/// The memory tier a planning run counts the leaves for: the one a process without a card
/// proves at, `PICO_GPU_MEM` or else the 32 GB tier. It is read from the variable and not from
/// Pico's config of the process, which latches on its first reading: a `cuda` build's prover
/// sets that config from its cards later in the same process, and is refused if the default
/// was latched before.
fn planning_tier() -> GpuMemoryTier {
    gpu_memory_tier_from_env().unwrap_or(GpuMemoryTier::Tier32GB)
}

fn other_tier(tier: GpuMemoryTier) -> GpuMemoryTier {
    match tier {
        GpuMemoryTier::Tier24GB => GpuMemoryTier::Tier32GB,
        GpuMemoryTier::Tier32GB => GpuMemoryTier::Tier24GB,
    }
}

/// The unsplit guest input and where to write, for [`explain_refusal`].
struct Refused<'a> {
    guest_export: &'a [u8],
    export_bin: &'a Path,
    request_bin: &'a Path,
    witness_bin: &'a Path,
    out: &'a Layout,
    limit: std::time::Duration,
}

/// What the author of a refused proof can be told beyond "rejected". For an error that is the
/// native check's refusal, two things are added: where the declaration whose check did not pass
/// is named (a private file: names never reach the terminal), and, for a check that seals
/// checked theorems (`sealed`: a leaf; the single run does not seal), when the same proof
/// passes with checked theorems left as theorems, the statement crate's advice. The error that
/// comes back has the kind of the refusal and names the private file that says what was
/// refused, for the lines printed after it and for the prompt. Any other error comes back as
/// it is.
fn explain_refusal(e: anyhow::Error, r: &Refused<'_>, sealed: bool) -> anyhow::Error {
    // Where the declaration is named: a private file only.
    let log = r.out.private(advice::REFUSED_DECLARATION);
    if let Some(alone) = e.downcast_ref::<precheck::OneDeclarationOverHeap>() {
        // The declaration is named in a private file only, like one whose check did not pass.
        let mut text = e.to_string();
        let name = alone
            .at
            .and_then(|index| crate::leaf::declaration_name(r.guest_export, index));
        let mut named = None;
        if let Some(name) = name {
            let line = format!(
                "the declaration whose check alone needs more than the guest's heap: {name}\n"
            );
            if std::fs::write(&log, line).is_ok() {
                text += &format!("\nThe declaration is named in {} (private).", log.display());
                named = Some(name);
            }
        }
        let said = anyhow::anyhow!(text);
        return match named {
            Some(name) => Kind::OneDeclarationHeap.of_declaration(said, &log, &name),
            None => Kind::OneDeclarationHeap.of(said),
        };
    }
    let Some(rejected) = e.downcast_ref::<precheck::Rejected>() else {
        return e;
    };
    let mut text = e.to_string();
    let name = rejected
        .at
        .and_then(|index| crate::leaf::declaration_name(r.guest_export, index));
    // The declaration, where the file that names it was written.
    let mut declaration = None;
    if let Some(name) = name {
        let line = format!("the declaration whose check did not pass: {name}\n");
        if std::fs::write(&log, line).is_ok() {
            text += &format!(
                "\nThe declaration whose check did not pass is named in {} (private).",
                log.display()
            );
            declaration = Some(name);
        }
    }
    let unsealed = sealed
        && precheck::passes_unsealed(
            r.export_bin,
            r.request_bin,
            r.witness_bin,
            &r.out.private("unsealed.log"),
            r.limit,
        );
    if unsealed {
        text += &format!("\nWhy: {}. {DEF_OF_A_PROPOSITION}", stmt::UNFOLDING_ADVICE);
    }
    // The checker's own error ends the check with status 1 and the rule as the last line of
    // its log; a declaration it does not accept is a panic of nanoda, with another status.
    let kind = match rejected.status.code() {
        _ if unsealed => Kind::UnfoldsPrivateTheorem,
        Some(1) => advice::kind_of_rule(&rejected.log),
        Some(_) if declaration.is_some() => Kind::DeclarationRefused,
        _ => Kind::Other,
    };
    // What says what was refused: the file with the declaration's name, or else the check's
    // own log.
    let said = anyhow::anyhow!(text);
    match declaration {
        Some(name) => kind.of_declaration(said, &log, &name),
        None => kind.naming(said, &rejected.log),
    }
}

/// What Lean says of the remedy the advice names.
const DEF_OF_A_PROPOSITION: &str = "Lean's linter warns about a `def` whose type is a \
    proposition; `set_option linter.defProp false` silences the warning.";

/// What decides between one run and several parts. Without `--split` the tool chooses, as
/// `--split auto` does, for the default checker. `None` where there is nothing to choose:
/// `--checker both` has no leaf program, so its proof is one run or none.
fn chosen_split(split: Option<SplitMode>, checker: Checker) -> Option<SplitMode> {
    match split {
        Some(mode) => Some(mode),
        None if checker == Checker::Nanoda => Some(SplitMode::Auto),
        None => None,
    }
}

/// What to do about a proof that one run does not hold, where one run was asked for.
const NEVER_WAY_OUT: &str = "--split never proves in one run or not at all: without it, or with \
    --split auto, the proof is made in several parts";

/// The same where there is no way to several parts.
const BOTH_WAY_OUT: &str = "`--checker both` proves in one run only: there is no leaf program for \
    the second checker. Without `--checker both` the default checker proves it in several parts";

/// How the global rows of one run stand against the limit of one proof. The precheck's estimate
/// is a band, and either of its ends can settle the question; where neither does, the run is
/// counted in the emulator, as a leaf is before it is proved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OneRunRows {
    /// Even the high end of the estimate is within the limit less the margin a leaf is filled
    /// to: one run holds the proof. Not counted.
    WithinByEstimate,
    /// Even the low end of the estimate is over the limit: taken as over, without a count, where
    /// the proof can be made in several parts instead. A split that was not needed costs time;
    /// it refuses nothing.
    OverByEstimate,
    /// The estimate does not decide: the count of the run in the emulator, to the run's end.
    Counted(crate::leaf::Counted),
    /// The same for a run whose count passed the limit and was stopped there: what was counted
    /// until then.
    Stopped(crate::leaf::Counted),
}

impl OneRunRows {
    /// The case `band` stands in against `limit`. `count` runs the guest in the emulator and
    /// says whether the run went to its end; it is called where the estimate does not decide.
    ///
    /// `splittable`: whether the proof can be made in several parts instead. Where it cannot
    /// (`--split never`, `--checker both`), a band whose low end is over the limit is counted
    /// too: nothing is refused on an estimate.
    fn settle(
        band: rows::Estimate,
        limit: u64,
        splittable: bool,
        count: impl FnOnce() -> Result<(crate::leaf::Counted, bool)>,
    ) -> Result<Self> {
        // The high end is held to the limit less the margin, the low end to the limit itself.
        let fill = crate::cutter::less_margin(limit, crate::cutter::ROW_MARGIN_PERCENT);
        Ok(if band.outlook(fill) == rows::Outlook::Fits {
            Self::WithinByEstimate
        } else if splittable && band.outlook(limit) == rows::Outlook::Over {
            Self::OverByEstimate
        } else {
            match count()? {
                (counted, true) => Self::Counted(counted),
                (counted, false) => Self::Stopped(counted),
            }
        })
    }

    /// Whether one run holds the proof.
    fn fits(&self, limit: u64) -> bool {
        match self {
            Self::WithinByEstimate => true,
            Self::OverByEstimate | Self::Stopped(_) => false,
            Self::Counted(counted) => counted.rows <= limit,
        }
    }

    /// The case, with the figures it rests on.
    fn said(&self, band: rows::Estimate, limit: u64) -> String {
        let estimate = band.of_limit(limit);
        match self {
            Self::WithinByEstimate => format!(
                "even the high end of the estimate of one run's global rows is within the \
                 limit of one proof less a margin of {}% ({estimate} of the limit)",
                crate::cutter::ROW_MARGIN_PERCENT
            ),
            Self::OverByEstimate => format!(
                "even the low end of the estimate of one run's global rows is over the limit \
                 of one proof ({estimate} of the limit)"
            ),
            Self::Counted(counted) => format!(
                "the estimate of one run's global rows does not decide ({estimate} of the \
                 limit), and its count in the emulator is {} units, {} of the {limit} units \
                 one proof holds",
                counted.rows,
                rows::percent(counted.rows, limit)
            ),
            Self::Stopped(counted) => format!(
                "the estimate of one run's global rows does not decide ({estimate} of the \
                 limit), and its count in the emulator passed the {limit} units one proof \
                 holds: {} units after {} chunk(s), where the count was stopped",
                counted.rows, counted.chunks
            ),
        }
    }
}

/// The band of the estimate of the global rows of one run, from the native check of the guest that
/// would run. For the guest of `--checker both` that check makes the requests of both checkers
/// without recording `eval_steps`, so its cycle estimate uses [`cutter::CostModel::without_eval_steps`]
/// and its runs stay under the same high end (`rows::NANODA_GUEST`). The low end decides nothing
/// for it: it has no way to several parts.
fn band_of(
    checker: Checker,
    estimate: &precheck::Estimate,
    export_bytes: u64,
    chunk_log2: u8,
) -> rows::Estimate {
    rows::NANODA_GUEST.estimate(
        predicted_cycles_for(checker, estimate, export_bytes),
        estimate.heap_peak,
        chunk_log2,
    )
}

/// The line that states what the tool chose, which of the three cases decided, and the figures
/// the choice rests on. `heap`: the heap of the check against the guest's.
fn choice_line(rows: &OneRunRows, band: rows::Estimate, limit: u64, heap: &str) -> String {
    let choice = if rows.fits(limit) {
        "one run"
    } else {
        "several parts"
    };
    let by = match rows {
        OneRunRows::Counted(_) | OneRunRows::Stopped(_) => "by count",
        _ => "on the estimate",
    };
    format!("choice: {choice}, {by}: {}; {heap}", rows.said(band, limit))
}

/// What is said before the single-run guest is run in the emulator for its count.
fn counting(
    band: rows::Estimate,
    limit: u64,
    chunk_log2: u8,
    tier: GpuMemoryTier,
    log: &Path,
) -> String {
    format!(
        "the estimate does not decide whether one run holds this proof's global rows ({} of \
         the limit of one proof): running the guest once in the emulator to count them, at \
         chunks of 2^{chunk_log2} instructions for GPU cards of the {} GB tier. Counting takes \
         several times as long as a dry run, and stops once the count has passed the limit; \
         the guest's output goes to {} (private)",
        band.of_limit(limit),
        crate::leaf::tier_gb(tier),
        log.display()
    )
}

/// What a dry run in one run says of its global rows: the exact count when the run was
/// counted, and otherwise that it was not, and why.
fn rows_of_a_dry_run(
    counted: Option<&crate::leaf::Counted>,
    uncounted: &str,
    limit: u64,
    chunk_log2: u8,
) -> String {
    match counted {
        Some(counted) => format!(
            "global rows of this run: {} units, {} of the limit of one proof, counted in the \
             emulator at chunks of 2^{chunk_log2} instructions for GPU cards of the {} GB tier",
            counted.rows,
            rows::percent(counted.rows, limit),
            crate::leaf::tier_gb(counted.tier)
        ),
        None => format!("global rows of this run: not counted ({uncounted})"),
    }
}

/// The guest's cycles as the native check predicts them: loading the binary export, then what
/// the checks ask of the allocator and (for `Checker::Nanoda`) how many `TypeChecker::eval`
/// steps they take (`cutter::CostModel`). `Checker::Both` runs two checkers without recording
/// `eval_steps`, so it keeps the pre-`eval_steps` byte/export model. A guide only: the heap
/// limit and the row limit are what gate proving.
fn predicted_cycles_for(checker: Checker, e: &precheck::Estimate, export_bytes: u64) -> u64 {
    let (bytes, requests) = e.checks();
    match checker {
        Checker::Nanoda => crate::cutter::CostModel::default().cycles_with_steps(
            export_bytes,
            bytes,
            requests,
            e.eval_steps,
        ),
        Checker::Both => {
            crate::cutter::CostModel::without_eval_steps().cycles(export_bytes, bytes, requests)
        }
    }
}

pub(crate) fn millions(n: u64) -> String {
    if n >= 1_000_000_000 {
        format!("{:.1}G", n as f64 / 1e9)
    } else {
        format!("{:.1}M", n as f64 / 1e6)
    }
}

pub(crate) fn seconds(ms: u64) -> String {
    format!("{} s", ms.div_ceil(1000))
}

fn minutes(ms: u64) -> String {
    match ms.div_ceil(60_000) {
        m if m < 120 => format!("{m} min"),
        m => format!("{:.1} h", m as f64 / 60.0),
    }
}

/// The private export, refused unless it starts with a Lean export's meta line: pruning indexes
/// into that line, so an empty or cut-off file would otherwise panic.
fn read_export(path: &Path) -> Result<Vec<u8>> {
    let export = std::fs::read(path)?;
    stmt::export_format_version(&export).context("private export: not a Lean export")?;
    Ok(export)
}

/// `elf` is a program Pico loads, with a heap this tool can size: asked of the file `--elf`
/// names before anything of an earlier run is changed. Pico's loader is the one the proving
/// ends on (a statically linked RV64 executable, its segments and entry point in order), so
/// an ELF of another machine is refused here and not after the proof is built.
fn require_a_guest_elf(elf: &[u8]) -> Result<()> {
    use pico_vm::compiler::riscv::compiler::{Compiler, SourceType};
    Compiler::new(SourceType::RISCV, elf)
        .map_err(|e| anyhow::anyhow!("the guest ELF could not be loaded: {e}"))?;
    heapsim::guest_heap_bytes(elf)?;
    Ok(())
}

/// `--export` names a file that begins as a Lean export does, with the meta line
/// [`read_export`] requires: asked before anything of an earlier run is changed, of the first
/// line alone. The file is read whole where it is used.
fn require_an_export(given: &Path) -> Result<()> {
    use std::io::{BufRead, Read};
    // The meta line is a few hundred bytes: a megabyte without a line's end is not one.
    let mut first = Vec::new();
    std::fs::File::open(given)
        .and_then(|file| std::io::BufReader::new(file.take(1 << 20)).read_until(b'\n', &mut first))
        .with_context(|| format!("--export `{}`", given.display()))?;
    stmt::export_format_version(&first)
        .with_context(|| format!("--export `{}` is not a Lean export", given.display()))?;
    Ok(())
}

/// An error whose text can name private declarations or quote private source: the details go to
/// `log` only, and the returned error carries just `what` and the path.
fn private_error(what: &str, e: impl std::fmt::Display, log: &Path) -> anyhow::Error {
    match std::fs::write(log, format!("{e:#}\n")) {
        Ok(()) => anyhow::anyhow!("{what}; details in {} (private)", log.display()),
        Err(w) => anyhow::anyhow!(
            "{what}, and the details could not be written to {}: {w}",
            log.display()
        ),
    }
}

/// Runs `work`, a call into Pico's prover, and returns a panic in it as an error that names its
/// cause. Not every failure of the prover comes back as an error: a card that runs out of memory
/// can be a panic. While the process proves, its output goes to the private log, a panic's message
/// with it, so that a panic let through would end the command without a word on the terminal.
pub(crate) fn caught<T, E: Into<anyhow::Error>>(
    work: impl FnOnce() -> std::result::Result<T, E>,
) -> Result<T> {
    // What `work` was using is dropped with the error, and not used again.
    let e = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(work)) {
        Ok(Ok(done)) => return Ok(done),
        Ok(Err(e)) => e.into(),
        Err(panic) => anyhow::anyhow!("Pico's prover panicked: {}", panic_message(&*panic)),
    };
    Err(advice::of_the_prover(e))
}

/// The message of a panic for the terminal: its first line, cut to 300 characters. The values
/// that a failed assertion compared stand on the lines after it, and can come from the private
/// run: they are in the log alone.
fn panic_message(panic: &(dyn std::any::Any + Send)) -> String {
    let said = match (panic.downcast_ref::<String>(), panic.downcast_ref::<&str>()) {
        (Some(said), _) => said.as_str(),
        (_, Some(said)) => said,
        _ => "",
    };
    match said.lines().map(str::trim).find(|line| !line.is_empty()) {
        Some(line) => line.chars().take(300).collect(),
        None => "without a message".into(),
    }
}

/// Names an unloadable guest ELF as such; other errors pass through.
fn build_error(e: anyhow::Error) -> anyhow::Error {
    match e.downcast_ref() {
        Some(pico_prover::ProveError::InvalidElf(why)) => {
            anyhow::anyhow!("the guest ELF could not be loaded: {why}")
        }
        _ => e,
    }
}

/// How a run of the guest was asked for, as far as the error of one that failed depends on it.
#[derive(Clone, Copy)]
struct Asked {
    checker: Checker,
    /// `--skip-precheck`: the native check, whose log has the reason of a refusal, did not run.
    skipped_precheck: bool,
}

/// The error of a run of the guest, or of its proof, that failed. `log` is where the guest and
/// Pico wrote while it ran: the error names it only if something is in it.
fn guest_failed(e: anyhow::Error, log: &Path, asked: Asked) -> anyhow::Error {
    match e.downcast_ref() {
        Some(pico_prover::ProveError::InvalidElf(_)) => return build_error(e),
        // Pico's bound on the global rows of one proof, met while the run was proved: one run
        // was chosen on an estimate, or was all that was asked for. Nothing in the log adds
        // to it, and the way out is the proof in several parts.
        Some(pico_prover::ProveError::TooManyGlobalRows { .. }) => {
            let said = format!("one run does not hold this proof: {e}");
            return match asked.checker {
                Checker::Nanoda => {
                    Kind::RowsOverOneRun.of(anyhow::anyhow!("{said}. Nothing was proved"))
                }
                Checker::Both => Kind::OneRunOnly.of(anyhow::anyhow!(
                    "{said}. `--checker both` proves in one run only: there is no leaf program \
                     for the second checker. Without `--checker both`, `--split always` proves \
                     it in several parts with the default checker. Nothing was proved"
                )),
            };
        }
        _ => {}
    }
    let kind = match advice::kind_of(&e) {
        Kind::Other => Kind::GuestOrProver,
        known => known,
    };
    let said = format!("the guest rejected the input or proving failed: {e}");
    with_its_log(said, kind, log, asked)
}

/// `said`, the error of a run of the guest, with the log the guest and Pico wrote into while
/// it ran: named if something is in it. A run can end without a word in its log, and the
/// reader is not sent to an empty file.
fn with_its_log(said: String, kind: Kind, log: &Path, asked: Asked) -> anyhow::Error {
    if std::fs::metadata(log).is_ok_and(|log| log.len() > 0) {
        return kind.naming(
            anyhow::anyhow!("{said} (guest output in {}, private)", log.display()),
            log,
        );
    }
    // Only where the failure may be the guest's refusal: an error of a known kind, such as a
    // card out of memory, has its own way on.
    let way_on = match asked.skipped_precheck && kind == Kind::GuestOrProver {
        true => {
            ". If the guest refused the proof, the native check, which --skip-precheck left \
             out, stops at the same and says why: run the command without --skip-precheck"
        }
        false => "",
    };
    kind.of(anyhow::anyhow!(
        "{said} (the guest and Pico wrote nothing: {} is empty){way_on}",
        log.display()
    ))
}

fn check_gpu(gpu: bool) -> Result<()> {
    if cfg!(feature = "cuda") {
        ensure!(
            gpu,
            "this pico-lean was built with `cuda` and proves on the GPU: pass --gpu"
        );
    } else {
        ensure!(
            !gpu,
            "--gpu needs a pico-lean built with `--features cuda` (Linux, NVIDIA GPU, CUDA Toolkit)"
        );
    }
    Ok(())
}

/// `statement.json` as text.
fn statement_text(s: &PublicStatement, vkey: Option<&str>) -> Result<String> {
    Ok(serde_json::to_string_pretty(&statement_json(s, vkey))? + "\n")
}

#[cfg(test)]
mod tests {
    /// Every build proves a split to its end, and says before it starts how to go on after a
    /// stop.
    #[test]
    fn the_plan_of_a_split_names_the_two_commands_that_go_on() {
        use std::path::Path;
        let plan_for = |wrap, gpu| {
            super::proving_plan(
                3,
                Path::new("out/private/split"),
                Path::new("out"),
                wrap,
                gpu,
            )
        };
        // A run on the GPU names the commands as it was started itself: a `cuda` build
        // refuses them without --gpu.
        let on_gpu = plan_for(Some(crate::wrap::System::Plonk), true);
        assert!(
            on_gpu.contains("`pico-lean prove-leaf out --gpu` goes on"),
            "{on_gpu}"
        );
        assert!(
            on_gpu.contains("`pico-lean aggregate out --gpu --plonk --keys <DIR>` makes"),
            "{on_gpu}"
        );
        let plan = |wrap| plan_for(wrap, false);
        // A wrap is of the aggregator's proof, and `aggregate` has to be asked for it again.
        for (system, flag) in [
            (crate::wrap::System::Groth16, "--groth16"),
            (crate::wrap::System::Plonk, "--plonk"),
        ] {
            let wrapped = plan(Some(system));
            assert!(
                wrapped.contains("then the aggregator's over them, which gnark wraps"),
                "{wrapped}"
            );
            assert!(
                wrapped.contains(&format!(
                    "`pico-lean aggregate out {flag} --keys <DIR>` makes"
                )),
                "{wrapped}"
            );
        }
        let plan = plan(None);
        assert!(plan.starts_with("proving 3 leaf proof(s), then the aggregator's over them. "));
        assert!(
            plan.contains("`pico-lean prove-leaf out` goes on"),
            "{plan}"
        );
        assert!(
            plan.contains("`pico-lean aggregate out` makes the proof"),
            "{plan}"
        );
        assert!(
            !plan.contains("cuda") && !plan.contains("GPU") && !plan.contains("--gpu"),
            "{plan}"
        );
    }

    /// A panic in the prover is an error with its cause, and of a kind with advice.
    #[test]
    fn a_panic_of_the_prover_is_an_error_that_names_its_cause() {
        use super::*;
        // The log of a run that wrote into it.
        let dir = tempfile::tempdir().unwrap();
        let log = &dir.path().join("prove.log");
        std::fs::write(log, "what the guest wrote\n").unwrap();
        let asked = Asked {
            checker: Checker::Nanoda,
            skipped_precheck: false,
        };
        let failed = |work: fn() -> Result<()>| guest_failed(caught(work).unwrap_err(), log, asked);
        let status = "Cuda(CudaError { name: \"cudaErrorMemoryAllocation\" })";
        let e = failed(|| {
            let allocated: std::result::Result<(), _> =
                Err("Cuda(CudaError { name: \"cudaErrorMemoryAllocation\" })".to_string());
            allocated.map_err(|e| panic!("device allocation failed: {e}\nnot this line"))
        });
        assert_eq!(advice::kind_of(&e), Kind::CardMemory);
        assert_eq!(
            e.to_string(),
            format!(
                "the guest rejected the input or proving failed: a card ran out of memory: Pico's \
                 prover panicked: device allocation failed: {status} (guest output in {}, \
                 private)",
                log.display()
            )
        );
        // An assertion: what it compared stays in the log.
        let e = failed(|| {
            assert_eq!(17, 4 + 4, "chunk 6");
            Ok(())
        });
        assert_eq!(advice::kind_of(&e), Kind::GuestOrProver);
        let said = e.to_string();
        assert!(said.contains("Pico's prover panicked: assertion"), "{said}");
        assert!(said.contains("chunk 6 (guest output in"), "{said}");
        assert!(!said.contains("17"), "{said}");
        // A long message is cut; one that is no text is still an error; an error stays one.
        let e = caught(|| -> Result<()> { panic!("{}", "x".repeat(4000)) }).unwrap_err();
        assert_eq!(e.to_string().matches('x').count(), 300);
        let e = caught(|| -> Result<()> { std::panic::panic_any(5u8) }).unwrap_err();
        assert!(e.to_string().ends_with("without a message"), "{e}");
        assert_eq!(caught(|| anyhow::Ok(7)).unwrap(), 7);
        let e = caught(|| -> Result<()> { bail!("refused") }).unwrap_err();
        assert_eq!(e.to_string(), "refused");
        let elf = || Err::<(), _>(pico_prover::ProveError::InvalidElf("no header".into()));
        let e = build_error(caught(elf).unwrap_err()).to_string();
        assert_eq!(e, "the guest ELF could not be loaded: no header");
    }

    // The lines after the error of a failed run send the reader to its log only if the run
    // wrote into it. With `--skip-precheck` an empty log has a way on, the native check that
    // was left out, for a failure that may be the guest's refusal.
    #[test]
    fn a_failed_run_names_its_log_only_if_the_log_holds_something() {
        use super::*;
        let dir = tempfile::tempdir().unwrap();
        let log = &dir.path().join("prove.log");
        let failed = |skipped_precheck| {
            let asked = Asked {
                checker: Checker::Nanoda,
                skipped_precheck,
            };
            guest_failed(anyhow::anyhow!("the guest panicked"), log, asked)
        };
        let read_the_log = "what to do: read the log named above for the reason";
        // No log at all, and one that is empty.
        for write in [false, true] {
            if write {
                std::fs::write(log, "").unwrap();
            }
            let e = failed(false);
            assert_eq!(advice::kind_of(&e), Kind::GuestOrProver);
            let said = e.to_string();
            assert!(
                said.ends_with(&format!(
                    "the guest panicked (the guest and Pico wrote nothing: {} is empty)",
                    log.display()
                )),
                "{said}"
            );
            assert!(!said.contains("--skip-precheck"), "{said}");
            assert!(!advice::lines(&e).iter().any(|line| line == read_the_log));
            let said = failed(true).to_string();
            assert!(
                said.contains(
                    "is empty). If the guest refused the proof, the native check, which \
                     --skip-precheck left out,"
                ) && said.ends_with("run the command without --skip-precheck"),
                "{said}"
            );
            assert!(!advice::lines(&failed(true))
                .iter()
                .any(|line| line == read_the_log));
            // A failure of a known kind is not the guest's refusal: its own way on stands
            // alone.
            let asked = Asked {
                checker: Checker::Nanoda,
                skipped_precheck: true,
            };
            let card = Kind::CardMemory.of(anyhow::anyhow!("a card ran out of memory"));
            let e = guest_failed(card, log, asked);
            assert_eq!(advice::kind_of(&e), Kind::CardMemory);
            let said = e.to_string();
            assert!(
                said.ends_with("is empty)") && !said.contains("--skip-precheck"),
                "{said}"
            );
            // A dry run whose guest committed nothing ends the same way.
            let nothing = || "the guest committed nothing".to_string();
            let said = with_its_log(nothing(), Kind::GuestOrProver, log, asked).to_string();
            assert!(
                said.starts_with("the guest committed nothing (the guest and Pico wrote nothing")
                    && said.ends_with("run the command without --skip-precheck"),
                "{said}"
            );
        }
        // A log with the guest's words in it is named, with or without the precheck.
        std::fs::write(log, "panicked at ...\n").unwrap();
        for skipped in [false, true] {
            let e = failed(skipped);
            let said = e.to_string();
            assert!(
                said.ends_with(&format!("(guest output in {}, private)", log.display())),
                "{said}"
            );
            assert_eq!(advice::lines(&e)[0], read_the_log);
        }
    }

    // `--export` is held to the first line of a Lean export before anything of an earlier
    // run is changed: a directory, an empty file and a file of another kind are refused.
    #[test]
    fn a_given_export_begins_as_a_lean_export_does() {
        let dir = tempfile::tempdir().unwrap();
        let given = dir.path().join("export.ndjson");
        let refused =
            |given: &std::path::Path| format!("{:#}", super::require_an_export(given).unwrap_err());
        let e = refused(dir.path());
        assert!(e.starts_with("--export `"), "{e}");
        let e = refused(&given);
        assert!(e.starts_with("--export `"), "{e}");
        for not_one in ["", "theorem t : True := trivial\n", "{\"meta\":{}}\n"] {
            std::fs::write(&given, not_one).unwrap();
            let e = refused(&given);
            assert!(e.contains("is not a Lean export"), "{e}");
        }
        let meta = "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"in\":1}\n";
        std::fs::write(&given, meta).unwrap();
        super::require_an_export(&given).unwrap();
    }

    // The last line of a run that ends with an error: before the run takes `public/` over it
    // says that the proof there is an earlier run's, afterwards where that proof is. A
    // taking over that fails says what became of the proof itself.
    #[test]
    fn a_failed_run_says_where_the_earlier_proof_is() {
        use crate::layout::{Layout, ProofKind, PROOF};
        let dir = tempfile::tempdir().unwrap();
        let out = Layout::new(&dir.path().join("out"));
        out.make().unwrap();
        for file in ProofKind::Compress.files() {
            std::fs::write(out.public(file), b"of an earlier run").unwrap();
        }
        let last = |public: &super::Public| {
            let e = public.said_with(anyhow::anyhow!("refused"), &out);
            crate::advice::lines(&e).pop().unwrap()
        };
        let mut public = super::Public::default();
        assert_eq!(
            last(&public),
            format!(
                "earlier proof: `{}` was not changed: it holds the COMPRESS proof of an earlier \
                 run, not of this command",
                out.public.display()
            )
        );
        public.take_over(&out).unwrap();
        assert!(!out.public(PROOF).exists());
        let kept = std::fs::read_dir(out.private("earlier")).unwrap();
        let kept: Vec<_> = kept.map(|entry| entry.unwrap().path()).collect();
        assert_eq!(kept.len(), 1);
        assert_eq!(
            last(&public),
            format!(
                "earlier proof: the COMPRESS proof that `public/` held when this run started is \
                 in `{}`",
                kept[0].display()
            )
        );
        // The next run: nothing was there to move, and nothing is said of an earlier proof.
        let mut public = super::Public::default();
        assert!(!last(&public).starts_with("earlier proof"));
        public.take_over(&out).unwrap();
        assert!(!last(&public).starts_with("earlier proof"));
        // A proof that cannot be moved: the error says that it is still in `public/`, and no
        // line is added to it.
        for file in ProofKind::Compress.files() {
            std::fs::write(out.public(file), b"of a later run").unwrap();
        }
        std::fs::remove_dir_all(out.private("earlier")).unwrap();
        std::fs::write(out.private("earlier"), b"in the way").unwrap();
        let mut public = super::Public::default();
        let e = public.take_over(&out).unwrap_err();
        assert!(format!("{e:#}").contains("It is still in"), "{e:#}");
        assert!(!last(&public).starts_with("earlier proof"));
        // A taking over that fails before the move, here because `private/` cannot be made:
        // nothing in `public/` was touched, and the last line says whose the proof there is.
        let blocked = Layout::new(&dir.path().join("blocked"));
        std::fs::create_dir_all(&blocked.public).unwrap();
        for file in ProofKind::Compress.files() {
            std::fs::write(blocked.public(file), b"of an earlier run").unwrap();
        }
        std::fs::write(&blocked.private, b"in the way").unwrap();
        let mut public = super::Public::default();
        assert!(public.take_over(&blocked).is_err());
        let e = public.said_with(anyhow::anyhow!("refused"), &blocked);
        assert_eq!(
            crate::advice::lines(&e).pop().unwrap(),
            format!(
                "earlier proof: `{}` was not changed: it holds the COMPRESS proof of an earlier \
                 run, not of this command",
                blocked.public.display()
            )
        );
    }

    // `--elf` is held to what Pico loads before anything of an earlier run is changed: a file
    // that is no ELF, an ELF of another machine, and one that is no executable are refused.
    #[test]
    fn a_given_elf_is_one_pico_loads() {
        let refused = |elf: &[u8]| format!("{:#}", super::require_a_guest_elf(elf).unwrap_err());
        let e = refused(b"theorem t : True := trivial\n");
        assert!(e.contains("the guest ELF could not be loaded"), "{e}");
        // A header alone: 64-bit, little-endian, no segments, of the type and machine given.
        let header = |e_type: u16, e_machine: u16| {
            let mut elf = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0];
            elf.extend([0u8; 8]);
            elf.extend(e_type.to_le_bytes());
            elf.extend(e_machine.to_le_bytes());
            elf.extend(1u32.to_le_bytes());
            elf.extend([0u8; 28]);
            elf.extend(64u16.to_le_bytes());
            elf.extend(56u16.to_le_bytes());
            elf.extend(0u16.to_le_bytes());
            elf.extend(64u16.to_le_bytes());
            elf.extend([0u8; 4]);
            assert_eq!(elf.len(), 64);
            elf
        };
        let (executable, shared, x86_64, riscv) = (2, 3, 62, 243);
        // The size of the heap can be read from each of them: that check alone let them pass.
        for elf in [header(executable, x86_64), header(shared, riscv)] {
            crate::heapsim::guest_heap_bytes(&elf).unwrap();
            let e = refused(&elf);
            assert!(e.contains("the guest ELF could not be loaded"), "{e}");
        }
        // The guests of this build are such programs.
        for checker in crate::checker::Checker::ALL {
            if let Ok(elf) = checker.load_elf(None) {
                super::require_a_guest_elf(&elf).unwrap();
            }
        }
    }

    // A run that Pico refuses at its end for its global rows is not "the guest rejected the
    // input", and no log has more to say: the error names the way out, the proof in several
    // parts, where the checker has one.
    #[test]
    fn a_run_over_the_row_limit_is_told_to_prove_in_several_parts() {
        use super::*;
        let dir = tempfile::tempdir().unwrap();
        let log = &dir.path().join("prove.log");
        std::fs::write(log, "a panic of a preparer\n").unwrap();
        let failed = |checker| {
            let over = pico_prover::ProveError::TooManyGlobalRows {
                count: 2_076_800,
                max: 2_076_672,
            };
            let asked = Asked {
                checker,
                skipped_precheck: false,
            };
            guest_failed(caught(|| Err::<(), _>(over)).unwrap_err(), log, asked)
        };
        let e = failed(Checker::Nanoda);
        assert_eq!(advice::kind_of(&e), Kind::RowsOverOneRun);
        let said = e.to_string();
        assert!(
            said.starts_with("one run does not hold this proof: ")
                && said.contains("reached 2076800, and a run may reach 2076672")
                && said.ends_with("Nothing was proved")
                && !said.contains("prove.log"),
            "{said}"
        );
        assert_eq!(
            advice::lines(&e)[0],
            "what to do: prove it in several parts: run the command again with `--split \
             always`, in place of `--split never` where it has that, and without \
             `--skip-precheck`, `--elf` and `--checker`, which a proof in several parts does \
             not take"
        );
        // The second checker has no leaf program: its way out is the default checker's.
        let e = failed(Checker::Both);
        assert_eq!(advice::kind_of(&e), Kind::OneRunOnly);
        let said = e.to_string();
        assert!(
            said.contains("Without `--checker both`, `--split always` proves it in several parts"),
            "{said}"
        );
        assert!(advice::lines(&e)[0].starts_with("guide: "));
    }

    #[test]
    fn an_export_without_a_meta_line_is_refused() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("export.ndjson");
        let meta = r#"{"meta":{"format":{"version":"3.1.0"}}}"#;
        for bad in ["", "\n\n", "{", &meta[..20]] {
            std::fs::write(&path, bad).unwrap();
            let e = super::read_export(&path).unwrap_err();
            assert!(
                e.to_string().contains("not a Lean export"),
                "{bad:?}: {e:#}"
            );
        }
        std::fs::write(&path, meta).unwrap();
        super::read_export(&path).unwrap();
    }

    /// Without `--split` the default checker's proof is made in one run or in several parts,
    /// as the precheck says. Nothing is chosen where there are no leaves to choose.
    #[test]
    fn without_split_the_tool_chooses_for_the_default_checker() {
        use super::{chosen_split, SplitMode};
        use crate::checker::Checker::{Both, Nanoda};
        assert_eq!(chosen_split(None, Nanoda), Some(SplitMode::Auto));
        assert_eq!(chosen_split(None, Both), None);
        for mode in [SplitMode::Auto, SplitMode::Never, SplitMode::Always] {
            assert_eq!(chosen_split(Some(mode), Nanoda), Some(mode));
        }
    }

    /// The three cases of one run's global rows, on both sides of each bound: the high end of
    /// the estimate against the limit less the margin, its low end against the limit, and in
    /// between the count, which alone is called for there.
    #[test]
    fn the_estimate_decides_at_either_end_and_the_count_in_between() {
        use super::OneRunRows::{self, Counted, OverByEstimate, Stopped, WithinByEstimate};
        use crate::{cutter, leaf, rows::Estimate};
        let limit = 100_000;
        let fill = cutter::less_margin(limit, cutter::ROW_MARGIN_PERCENT);
        assert!(fill < limit);
        let counted = |rows| leaf::Counted {
            cycles: 1,
            chunks: 1,
            rows,
            tier: super::GpuMemoryTier::Tier32GB,
        };
        // For a proof that can be made in several parts instead, the count is taken in the
        // middle case and nowhere else.
        let settle_for = |splittable, low, high, rows: u64, complete| {
            let mut calls = 0;
            let case = OneRunRows::settle(Estimate { low, high }, limit, splittable, || {
                calls += 1;
                Ok((counted(rows), complete))
            })
            .unwrap();
            (case, calls)
        };
        let settle = |low, high, rows| settle_for(true, low, high, rows, true);
        // The high end: within the limit less the margin up to it, counted from one unit over.
        assert_eq!(settle(10, fill, 1), (WithinByEstimate, 0));
        assert_eq!(settle(10, fill + 1, 1), (Counted(counted(1)), 1));
        // Between the limit less the margin and the limit the estimate does not decide either.
        assert_eq!(settle(10, limit, 1), (Counted(counted(1)), 1));
        // The low end: counted up to the limit, over from one unit more.
        assert_eq!(settle(limit, limit * 3, 1), (Counted(counted(1)), 1));
        assert_eq!(settle(limit + 1, limit * 3, 1), (OverByEstimate, 0));
        // Where a split is excluded (`--split never`, `--checker both`), the first two cases
        // are the same, and a low end over the limit is counted too: no estimate refuses.
        assert_eq!(settle_for(false, 10, fill, 1, true), (WithinByEstimate, 0));
        assert_eq!(
            settle_for(false, 10, fill + 1, 1, true),
            (Counted(counted(1)), 1)
        );
        assert_eq!(
            settle_for(false, limit + 1, limit * 3, 7, true),
            (Counted(counted(7)), 1)
        );
        // A count that was stopped over the limit is told apart from one that ended.
        assert_eq!(
            settle_for(false, limit + 1, limit * 3, limit + 9, false),
            (Stopped(counted(limit + 9)), 1)
        );
        assert_eq!(
            settle_for(true, 10, limit, limit + 9, false),
            (Stopped(counted(limit + 9)), 1)
        );
        // What each case comes to, and the count on both sides of the limit.
        assert!(WithinByEstimate.fits(limit));
        assert!(!OverByEstimate.fits(limit));
        assert!(Counted(counted(limit)).fits(limit));
        assert!(!Counted(counted(limit + 1)).fits(limit));
        assert!(!Stopped(counted(limit + 1)).fits(limit));
        // A count that fails is the run's failure: no case is made up for it.
        let failed = OneRunRows::settle(
            Estimate {
                low: 10,
                high: limit,
            },
            limit,
            true,
            || anyhow::bail!("the guest did not accept its input"),
        );
        assert!(failed.is_err());
        // The margin is the one a leaf is filled to, whatever the limit.
        assert_eq!(
            fill,
            cutter::Budgets {
                row_limit: limit,
                row_margin_percent: cutter::ROW_MARGIN_PERCENT,
                ..budgets()
            }
            .row_fill()
        );
    }

    fn budgets() -> crate::cutter::Budgets {
        crate::cutter::Budgets {
            cycles: u64::MAX,
            heap: u64::MAX,
            heap_alone: u64::MAX,
            row_limit: u64::MAX,
            row_margin_percent: 0,
            chunk_log2: 23,
        }
    }

    /// The choice is stated in one line: what was chosen, which of the three cases decided,
    /// and the figures, with the exact count where the run was counted.
    #[test]
    fn the_choice_is_stated_with_its_case_and_its_figures() {
        use super::OneRunRows::{Counted, OverByEstimate, Stopped, WithinByEstimate};
        use crate::rows::Estimate;
        let band = Estimate {
            low: 400,
            high: 1900,
        };
        let heap = "guest heap 5 of 1909 MiB";
        let line = |rows, limit| super::choice_line(&rows, band, limit, heap);
        let figures = |rows| crate::leaf::Counted {
            cycles: 7,
            chunks: 2,
            rows,
            tier: super::GpuMemoryTier::Tier32GB,
        };
        let counted = |rows| Counted(figures(rows));
        let stopped = line(Stopped(figures(1300)), 1000);
        assert!(
            stopped.starts_with("choice: several parts, by count: "),
            "{stopped}"
        );
        assert!(
            stopped.contains(
                "its count in the emulator passed the 1000 units one proof holds: 1300 units \
                 after 2 chunk(s), where the count was stopped"
            ),
            "{stopped}"
        );
        let within = line(WithinByEstimate, 2000);
        assert!(
            within.starts_with("choice: one run, on the estimate: even the high end"),
            "{within}"
        );
        assert!(
            within.contains("less a margin of 5% (20.0% to 95.0% of the limit)"),
            "{within}"
        );
        assert!(within.ends_with("; guest heap 5 of 1909 MiB"), "{within}");
        let over = line(OverByEstimate, 300);
        assert!(
            over.starts_with("choice: several parts, on the estimate: even the low end"),
            "{over}"
        );
        assert!(over.contains("(133% to 633% of the limit)"), "{over}");
        let fits = line(counted(1000), 1000);
        assert!(fits.starts_with("choice: one run, by count: "), "{fits}");
        assert!(
            fits.contains(
                "its count in the emulator is 1000 units, 100% of the 1000 units one proof holds"
            ),
            "{fits}"
        );
        let does_not = line(counted(1001), 1000);
        assert!(
            does_not.starts_with("choice: several parts, by count: "),
            "{does_not}"
        );
        assert!(
            does_not.contains("does not decide (40.0% to 190% of the limit)")
                && does_not.contains("is 1001 units, 100% of the 1000 units one proof holds"),
            "{does_not}"
        );
    }

    /// A dry run in one run gives the exact rows when it counted them, and otherwise says that
    /// it did not, and why.
    #[test]
    fn a_dry_run_says_its_rows_or_why_they_were_not_counted() {
        let counted = crate::leaf::Counted {
            cycles: 7,
            chunks: 1,
            rows: 1540,
            tier: super::GpuMemoryTier::Tier24GB,
        };
        let exact = super::rows_of_a_dry_run(Some(&counted), "", 2000, 22);
        assert_eq!(
            exact,
            "global rows of this run: 1540 units, 77.0% of the limit of one proof, counted in \
             the emulator at chunks of 2^22 instructions for GPU cards of the 24 GB tier"
        );
        let why = "--skip-precheck leaves no estimate to decide from";
        assert_eq!(
            super::rows_of_a_dry_run(None, why, 2000, 23),
            format!("global rows of this run: not counted ({why})")
        );
    }

    /// What is said when the tool decides for several parts, before the refusal of an option
    /// that needs one run: no way to one run is named, since `--split never` refuses too.
    #[test]
    fn what_several_parts_mean_is_said_when_they_are_decided() {
        let refusal = super::several_parts("one run would not fit the guest's heap");
        assert_eq!(
            refusal,
            "this proof takes several parts (one run would not fit the guest's heap)"
        );
        for way_out in [super::NEVER_WAY_OUT, super::BOTH_WAY_OUT] {
            assert!(way_out.contains("several parts"), "{way_out}");
        }
        assert!(!super::BOTH_WAY_OUT.contains("--split auto"));
        assert!(super::BOTH_WAY_OUT.contains("no leaf program"));
        assert!(super::NEVER_WAY_OUT.contains("--split auto"));
    }

    /// The budgets of a leaf are refused where no leaf is made: with `--split never` and with
    /// `--checker both`. They would do nothing there, without a word.
    #[test]
    fn leaf_budgets_are_refused_where_no_leaf_is_made() {
        let args = |split, cycles: Option<u64>, heap_mib: Option<u64>| super::ProveArgs {
            file: Some("nowhere/MyProof.lean".into()),
            theorem: "Foo.t".into(),
            challenge: "nowhere/Challenge.lean".into(),
            project: None,
            out: "nowhere/out".into(),
            gpu: false,
            elf: None,
            checker: crate::checker::Checker::Nanoda,
            env_args: Default::default(),
            execute_only: true,
            wrap: None,
            export: None,
            skip_precheck: false,
            precheck_timeout: std::num::NonZeroU64::MIN,
            ignore_heap_estimate: false,
            split,
            split_cycles: cycles.and_then(std::num::NonZeroU64::new),
            split_heap_mib: heap_mib.and_then(std::num::NonZeroU64::new),
            no_overlap: false,
            faults: vec![],
            concurrency: None,
            threads: None,
            emulation_workers: None,
            chunk_size_log2: None,
        };
        let refusal = |a| format!("{:#}", super::run(a).unwrap_err());
        for (cycles, heap_mib) in [(Some(1_000_000), None), (None, Some(100))] {
            let e = refusal(args(Some(super::SplitMode::Never), cycles, heap_mib));
            assert!(e.starts_with("--split-cycles and --split-heap-mib"), "{e}");
            let both = super::ProveArgs {
                checker: crate::checker::Checker::Both,
                ..args(None, cycles, heap_mib)
            };
            let e = refusal(both);
            assert!(e.starts_with("--split-cycles and --split-heap-mib"), "{e}");
        }
        // Where leaves are made, and where no budget is given, the run gets as far as looking
        // for the project, which is not there.
        for (split, cycles) in [
            (Some(super::SplitMode::Auto), Some(1_000_000)),
            (Some(super::SplitMode::Always), Some(1_000_000)),
            // Without `--split` the tool chooses, and may make leaves.
            (None, Some(1_000_000)),
            (None, None),
        ] {
            let e = refusal(args(split, cycles, None));
            assert!(!e.contains("budgets of a leaf"), "{e}");
        }
        assert!(!std::path::Path::new("nowhere").exists());
    }

    /// `--elf` with `--split always` is refused from the flags, before anything is looked for:
    /// no file, project or key of these arguments exists. A wrap is not: it goes with a split.
    #[test]
    fn a_split_refuses_elf_before_any_work() {
        let args = |elf: Option<&str>, groth16: bool, execute_only: bool| super::ProveArgs {
            file: Some("nowhere/MyProof.lean".into()),
            theorem: "Foo.t".into(),
            challenge: "nowhere/Challenge.lean".into(),
            project: None,
            out: "nowhere/out".into(),
            gpu: false,
            elf: elf.map(Into::into),
            checker: crate::checker::Checker::Nanoda,
            env_args: Default::default(),
            execute_only,
            wrap: groth16.then(|| {
                crate::wrap::Options::Groth16(crate::groth16::Options {
                    keys: "nowhere/keys".into(),
                    setup: false,
                })
            }),
            export: None,
            skip_precheck: false,
            precheck_timeout: std::num::NonZeroU64::MIN,
            ignore_heap_estimate: false,
            split: Some(super::SplitMode::Always),
            split_cycles: None,
            split_heap_mib: None,
            no_overlap: false,
            faults: vec![],
            concurrency: None,
            threads: None,
            emulation_workers: None,
            chunk_size_log2: None,
        };
        let refusal = |a| format!("{:#}", super::run(a).unwrap_err());
        let elf = refusal(args(Some("nowhere/guest.elf"), false, false));
        assert!(elf.starts_with("--elf names the single-run guest"), "{elf}");
        let both = refusal(args(Some("nowhere/guest.elf"), true, false));
        assert!(
            both.starts_with("--elf names the single-run guest"),
            "{both}"
        );
        // A dry run would not look at the ELF either, where the leaf guest is built in.
        if crate::vkey::Program::Leaf.embedded_elf().is_ok() {
            let dry = refusal(args(Some("nowhere/guest.elf"), false, true));
            assert!(dry.starts_with("--elf names the single-run guest"), "{dry}");
        }
        // Without `--elf`, with a wrap or without: the run gets as far as looking for what does
        // not exist. In a build without the leaf or the aggregator program it is refused for
        // that, from the flags as well.
        let programs = [crate::vkey::Program::Leaf, crate::vkey::Program::Agg]
            .map(crate::vkey::Program::embedded_elf);
        let absent = programs.iter().find_map(|program| program.as_ref().err());
        for groth16 in [false, true] {
            let e = refusal(args(None, groth16, false));
            match absent {
                None => assert!(!e.contains("several parts") && !e.contains("wrap"), "{e}"),
                Some(absent) => assert!(e.starts_with(&format!("{absent:#}")), "{e}"),
            }
        }
        // A dry run proves nothing, and is not asked for them.
        let dry = refusal(args(None, false, true));
        assert!(!dry.contains("several parts"), "{dry}");
        assert!(!std::path::Path::new("nowhere").exists());
    }

    /// A proof in several parts whose committed bytes are not the expected statement writes
    /// nothing to `public/`, and is refused for that before the proof is looked at.
    #[test]
    fn a_split_that_commits_another_statement_writes_no_public_file() {
        use crate::{
            layout::Layout,
            splitprove::AggregatorProof,
            stmt::{self, PublicStatement},
        };
        let statement = |target: &str| PublicStatement {
            format_version: stmt::FORMAT_VERSION,
            checker_id: [1; 32],
            lean_export_format: "3.1.0".into(),
            target: target.into(),
            statement_digest: [2; 32],
            public_env_root: [3; 32],
            axiom_whitelist_digest: [4; 32],
        };
        let tmp = tempfile::tempdir().unwrap();
        let mut out = Layout::new(tmp.path());
        out.create().unwrap();
        let proof = AggregatorProof {
            fresh: super::Fresh::Compress(vec![]),
            vk_bundle: vec![],
            committed: statement("Foo.other").encode(),
        };
        let again = super::Again::SameCommand;
        let e =
            super::finish_split(&mut out, proof, None, &statement("Foo.t"), 2, &again).unwrap_err();
        assert!(
            e.to_string()
                .contains("a statement other than the challenge's"),
            "{e}"
        );
        assert_eq!(std::fs::read_dir(&out.public).unwrap().count(), 0);
        // A proof of another statement is a verdict on the proof: nothing is kept of it, and
        // the error does not say that anything is.
        assert!(!out.private(crate::kept::DIR).exists());
        assert!(!e.to_string().contains("kept"), "{e}");
    }

    /// The proof of `examples/quick` that the repository ships, with its bundle and committed
    /// bytes: a proof by the embedded guest that verifies.
    #[cfg(pico_lean_embedded_elf)]
    fn shipped_proof() -> [Vec<u8>; 3] {
        use crate::layout::{BUNDLE, COMMITTED, PROOF};
        let dir =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples/quick/proof/public");
        [PROOF, BUNDLE, COMMITTED].map(|name| std::fs::read(dir.join(name)).unwrap())
    }

    /// Where a run would start proving, with a proof an earlier run kept: released if it is a
    /// proof of exactly what is asked now, and removed if it is not. And a release that fails
    /// once the proof exists leaves the proof kept, says so, and is finished by the next run.
    #[cfg(all(unix, pico_lean_embedded_elf, pico_lean_embedded_elf_agg))]
    #[test]
    fn a_kept_proof_is_released_only_as_a_proof_of_what_is_asked_now() {
        use std::os::unix::fs::PermissionsExt;

        use super::{Again, Fresh, Proved};
        use crate::{
            checker::Checker,
            kept,
            layout::{Layout, BUNDLE, COMMITTED, PROOF, STATEMENT_JSON},
            stmt::PublicStatement,
            wrap,
        };
        let [proof, bundle, committed] = shipped_proof();
        let expected = PublicStatement::decode(&committed).unwrap();
        let elf = Checker::Nanoda.load_elf(None).unwrap();
        let (again, asked) = (Again::SameCommand, Proved::InOneRun(&elf));
        let tmp = tempfile::tempdir().unwrap();
        // An output directory in which a run kept `proof` and did not release it, as the next
        // run finds it once it has started.
        let found = |name: &str, proof: &[u8]| {
            let out = Layout::new(&tmp.path().join(name));
            out.create().unwrap();
            kept::save(&out, Fresh::Compress(proof.to_vec()), &bundle, &committed).unwrap();
            out.create().unwrap();
            out.require_empty_public().unwrap();
            assert!(out.private(kept::DIR).is_dir());
            out
        };
        let public = |out: &Layout| -> Vec<String> {
            let mut names: Vec<String> = std::fs::read_dir(&out.public)
                .unwrap()
                .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
                .collect();
            names.sort();
            names
        };

        // Exactly what is asked: released with the checks of a run of its own, and no longer
        // kept.
        let mut out = found("asked", &proof);
        let vkey = super::release_kept(&mut out, &expected, asked, &mut None, &again);
        let vkey = vkey.unwrap().expect("released");
        assert_eq!(vkey, super::vkey_of_bundle(&bundle).unwrap());
        assert_eq!(public(&out), [BUNDLE, COMMITTED, PROOF, STATEMENT_JSON]);
        assert_eq!(std::fs::read(out.public(PROOF)).unwrap(), proof);
        assert_eq!(std::fs::read(out.public(BUNDLE)).unwrap(), bundle);
        assert_eq!(std::fs::read(out.public(COMMITTED)).unwrap(), committed);
        assert!(!out.private(kept::DIR).exists());
        // Nothing kept: nothing is done, and the run proves.
        let released = super::release_kept(&mut out, &expected, asked, &mut None, &again);
        assert!(released.unwrap().is_none());

        // Not what is asked now, each for its own reason: the run proves, and nothing of the
        // kept proof is left or written.
        let not_asked = |out: &mut Layout, expected: &PublicStatement, asked: Proved| {
            let finished = kept::load(out).unwrap().unwrap();
            let why = super::not_what_is_asked(&finished, expected, asked, None);
            let released = super::release_kept(out, expected, asked, &mut None, &again);
            assert!(released.unwrap().is_none());
            assert!(!out.private(kept::DIR).exists() && public(out).is_empty());
            why.unwrap().expect("a reason")
        };
        // The theorem's statement was changed since.
        let changed = PublicStatement {
            statement_digest: [7; 32],
            ..expected.clone()
        };
        let why = not_asked(&mut found("statement", &proof), &changed, asked);
        assert_eq!(why, "is for another statement");
        // The same statement by another program: here the aggregator is asked for.
        let why = not_asked(
            &mut found("program", &proof),
            &expected,
            Proved::InSeveralParts,
        );
        assert_eq!(why, "is a proof of another program");
        // A byte of the kept proof changed.
        let mut damaged = proof.clone();
        let middle = damaged.len() / 2;
        damaged[middle] ^= 1;
        let why = not_asked(&mut found("damaged", &damaged), &expected, asked);
        assert!(why.starts_with("does not verify ("), "{why}");
        // A wrap is asked for now: a COMPRESS proof does not serve one.
        let out = found("wrap", &proof);
        let finished = kept::load(&out).unwrap().unwrap();
        let groth16 = Some(wrap::System::Groth16);
        let why = super::not_what_is_asked(&finished, &expected, asked, groth16);
        assert_eq!(
            why.unwrap().unwrap(),
            "is a COMPRESS proof, and this run is asked for a Groth16 wrap"
        );
        // What is kept but is no complete save.
        let mut out = found("cut", &proof);
        std::fs::remove_file(out.private(kept::DIR).join("state.json")).unwrap();
        let released = super::release_kept(&mut out, &expected, asked, &mut None, &again);
        assert!(released.unwrap().is_none() && !out.private(kept::DIR).exists());

        // A release that fails once the proof exists, here because nothing can be written
        // under `private/`: the error says what failed, that the proof is kept and where, and
        // what releases it. The same run again, with the cause removed, releases it.
        // SAFETY: a call of the C library that takes nothing.
        if unsafe { libc::geteuid() } != 0 {
            let mut out = found("failed", &proof);
            let mode = |m| std::fs::Permissions::from_mode(m);
            std::fs::set_permissions(&out.private, mode(0o500)).unwrap();
            let failed = super::release_kept(&mut out, &expected, asked, &mut None, &again);
            std::fs::set_permissions(&out.private, mode(0o700)).unwrap();
            let e = failed.unwrap_err().to_string();
            let kept = out.private(kept::DIR);
            assert!(e.starts_with("cannot create `"), "{e}");
            assert!(
                e.contains(&format!(
                    "\nThe proof itself was made, and is kept in {} (private). Once the cause is \
                     removed, the same command, run again, releases it without proving again. \
                     To prove anew instead, remove that directory",
                    kept.display()
                )),
                "{e}"
            );
            assert!(kept.is_dir() && public(&out).is_empty());
            let mut out = Layout::new(&tmp.path().join("failed"));
            out.create().unwrap();
            let released = super::release_kept(&mut out, &expected, asked, &mut None, &again);
            assert!(released.unwrap().is_some() && !kept.exists());
            assert_eq!(public(&out), [BUNDLE, COMMITTED, PROOF, STATEMENT_JSON]);
        }
    }

    /// The same under a wrap: what is kept is gnark's input, which serves either wrap. A gnark
    /// step that fails leaves it as it was, and the next run wraps it without proving.
    #[cfg(all(unix, pico_lean_embedded_elf))]
    #[test]
    fn a_kept_wrap_input_is_wrapped_by_the_next_run() {
        use super::{Again, Proved};
        use crate::{
            checker::Checker,
            kept,
            layout::{Layout, COMMITTED, PLONK_PROOF, STATEMENT_JSON},
            plonk,
            stmt::PublicStatement,
            wrap,
        };
        let [_, bundle, committed] = shipped_proof();
        let expected = PublicStatement::decode(&committed).unwrap();
        let elf = Checker::Nanoda.load_elf(None).unwrap();
        let (again, asked) = (Again::SameCommand, Proved::InOneRun(&elf));
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().canonicalize().unwrap();
        let mut out = Layout::new(&dir.join("out"));
        out.create().unwrap();
        let keys = dir.join("keys");
        std::fs::create_dir(&keys).unwrap();
        std::fs::write(keys.join("vk"), "vk").unwrap();
        // Kept by a run that was asked for Groth16; the next run is asked for PLONK.
        let files: [&[u8]; 2] = [b"the circuit", b"the witness"];
        let input = kept::keep_wrap_input(&out, &bundle, &committed, wrap::System::Groth16, files);
        let finished = kept::load(&out).unwrap().unwrap();
        let line = super::kept_line(&finished, &input, Some(wrap::System::Plonk));
        assert!(
            line.contains("made by an earlier run with --groth16")
                && line.contains("it is wrapped with --plonk and released without proving again"),
            "{line}"
        );
        // It does not serve a run without a wrap.
        let why = super::not_what_is_asked(&finished, &expected, asked, None);
        assert_eq!(
            why.unwrap().unwrap(),
            "is the input of a gnark wrap, and this run is asked for a COMPRESS proof"
        );
        let kept_files = || {
            let read = |name| std::fs::read(input.join("wrap").join(name)).unwrap();
            [
                read(pico_prover::WRAP_CONSTRAINTS_FILE),
                read(pico_prover::WRAP_WITNESS_FILE),
            ]
        };

        // gnark does not run: the release fails, the input is kept as it was.
        let broken = dir.join("broken");
        std::fs::create_dir(&broken).unwrap();
        let backend = plonk::tests::fake_backend(&broken, "no such backend", 1);
        let mut plan = Some(wrap::Plan::Plonk(plonk::tests::plan_with(
            backend,
            keys.clone(),
        )));
        let failed = super::release_kept(&mut out, &expected, asked, &mut plan, &again);
        let e = failed.unwrap_err().to_string();
        assert!(
            e.contains("The proof itself was made, and is kept in") && e.contains("(private)"),
            "{e}"
        );
        assert_eq!(
            kept_files(),
            [b"the circuit".to_vec(), b"the witness".to_vec()]
        );
        assert_eq!(std::fs::read_dir(&out.public).unwrap().count(), 0);

        // The next run, with a backend that works: wrapped from the kept input, released, and
        // no longer kept.
        let mut out = Layout::new(&dir.join("out"));
        out.create().unwrap();
        let backend = plonk::tests::recording_backend(&dir);
        let mut plan = Some(wrap::Plan::Plonk(plonk::tests::plan_with(backend, keys)));
        let released = super::release_kept(&mut out, &expected, asked, &mut plan, &again);
        assert_eq!(
            released.unwrap().unwrap(),
            super::vkey_of_bundle(&bundle).unwrap()
        );
        assert!(plan.is_none());
        assert_eq!(
            std::fs::read_to_string(dir.join("staged")).unwrap(),
            format!(
                "{} {} ",
                pico_prover::WRAP_CONSTRAINTS_FILE,
                pico_prover::WRAP_WITNESS_FILE
            )
        );
        assert_eq!(
            std::fs::read(out.public(PLONK_PROOF)).unwrap(),
            b"the proof"
        );
        assert_eq!(std::fs::read(out.public(COMMITTED)).unwrap(), committed);
        assert!(out.public(STATEMENT_JSON).is_file());
        assert_eq!(std::fs::read_dir(&out.public).unwrap().count(), 3);
        assert!(!out.private(kept::DIR).exists());
    }

    /// What follows the error of a release that failed once the proof existed.
    #[test]
    fn a_failure_after_the_proof_says_where_the_proof_is_and_what_releases_it() {
        use std::path::Path;

        use super::{after_the_proof, aggregate_again, Again};
        use crate::wrap::System;
        let failed = || anyhow::anyhow!("gnark prove failed (exit status: 137)");
        let kept = Path::new("out/private/release");
        let said = after_the_proof(failed(), Some(kept), &Again::SameCommand);
        // A kind of its own: the error's own words say what to do, and the guide has the case.
        assert_eq!(
            crate::advice::kind_of(&said),
            crate::advice::Kind::ProofKept
        );
        assert_eq!(crate::advice::lines(&said).len(), 1);
        let said = said.to_string();
        assert_eq!(
            said,
            "gnark prove failed (exit status: 137)\nThe proof itself was made, and is kept in \
             out/private/release (private). Once the cause is removed, the same command, run \
             again, releases it without proving again. To prove anew instead, remove that \
             directory"
        );
        // A `prove` that made the proof in several parts is refused over its leaf proofs:
        // `aggregate` releases, asked again for the wrap and for the GPU of a `cuda` build.
        let out = Path::new("out");
        assert_eq!(
            aggregate_again(out, None, false),
            "`pico-lean aggregate out`"
        );
        let command = aggregate_again(out, Some(System::Plonk), true);
        assert_eq!(
            command,
            "`pico-lean aggregate out --gpu --plonk --keys <DIR>`"
        );
        let said = after_the_proof(failed(), Some(kept), &Again::Aggregate(command)).to_string();
        assert!(
            said.contains(
                "Once the cause is removed, `pico-lean aggregate out --gpu --plonk --keys \
                 <DIR>` releases it without proving again"
            ),
            "{said}"
        );
        // A proof that is on no disk is not said to be kept.
        let said = after_the_proof(failed(), None, &Again::SameCommand).to_string();
        assert!(
            said.ends_with("could not be kept on disk: it is lost with this run")
                && !said.contains("releases it"),
            "{said}"
        );
    }

    /// `prove-leaf` and `aggregate` have no Challenge to hold a stored split to: they say what
    /// it is for, so that the prover can.
    #[test]
    fn the_commands_on_a_stored_split_say_what_it_is_for() {
        use crate::stmt::{self, PublicStatement};
        let said = super::stored_for(&PublicStatement {
            format_version: stmt::FORMAT_VERSION,
            checker_id: [1; 32],
            lean_export_format: "3.1.0".into(),
            target: "Foo.t".into(),
            statement_digest: [0xab; 32],
            public_env_root: [3; 32],
            axiom_whitelist_digest: [4; 32],
        });
        let digest = format!("0x{}", "ab".repeat(32));
        assert!(
            said.starts_with(&format!(
                "the split stored here is for `Foo.t`, statement digest {digest}. "
            )),
            "{said}"
        );
        assert!(
            said.contains("`pico-lean statement <Challenge> --theorem Foo.t` prints the digest"),
            "{said}"
        );
    }

    #[test]
    fn leaves_are_emulated_as_memory_allows() {
        let at_once = |mem_gib, leaf_cap| {
            crate::rows::plan_emulations(256, mem_gib, leaf_cap)
                .at_once
                .get()
        };
        let w_gib =
            crate::rows::emulation_gib(crate::rows::plan_emulations(256, 64, 8).workers.get());
        // Bounded by host RAM (`rows::emulation_gib`), never none, one when RAM is unknown.
        assert_eq!(
            [at_once(8, 8), at_once(18, 8), at_once(64, 8)],
            [1, 2, (64 / w_gib) as usize]
        );
        // Nor more than `MOST_LEAVES_AT_ONCE`, whatever leaf cap was asked for.
        assert_eq!(at_once(1024, 64), crate::split::MOST_LEAVES_AT_ONCE);
        assert_eq!(
            [at_once(1024, 8), at_once(1024, 1), at_once(0, 8)],
            [8, 1, 1]
        );
    }

    /// What refuses `aggregate` before it proves comes before anything of an earlier run is
    /// moved or removed: its flags, a file in `public/` that this tool did not write, a
    /// stored split that cannot be read. Such a run leaves `public/` as it found it, with the
    /// proof an earlier run released there. A directory that holds no split is left as it is.
    #[test]
    fn a_refused_aggregate_changes_nothing_of_an_earlier_run() {
        use crate::layout::{Layout, BUNDLE, COMMITTED, EARLIER, PROOF};
        let tmp = tempfile::tempdir().unwrap();
        let args = |out: &std::path::Path| super::StoredArgs {
            out: out.into(),
            gpu: false,
            concurrency: None,
            emulation_workers: None,
            chunk_size_log2: None,
            faults: vec![],
        };
        let released = [BUNDLE, COMMITTED, PROOF, crate::layout::STATEMENT_JSON];
        let earlier = |name: &str| {
            let out = Layout::new(&tmp.path().join(name));
            out.create().unwrap();
            for file in released {
                std::fs::write(out.public(file), b"of an earlier run").unwrap();
            }
            out
        };
        let files = |out: &Layout| -> Vec<String> {
            let mut names: Vec<String> = std::fs::read_dir(&out.public)
                .unwrap()
                .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
                .collect();
            names.sort();
            names
        };
        // A build without the aggregator program is refused for that, from its build alone,
        // where another build is refused for what the directory holds.
        let absent = crate::vkey::Program::Agg.embedded_elf().err();
        let refused_for = |e: &anyhow::Error, reason: &str| {
            let e = format!("{e:#}");
            match &absent {
                None => assert!(e.contains(reason), "{e}"),
                Some(absent) => assert!(e.starts_with(&format!("{absent:#}")), "{e}"),
            }
        };
        // A stored split that cannot be read: refused, and the earlier run's proof is where
        // it was. Nothing was moved.
        let out = earlier("split");
        std::fs::create_dir_all(out.private("split")).unwrap();
        std::fs::write(out.private("split").join(crate::split::PLAN), b"{}").unwrap();
        let e = super::aggregate_cmd(args(&tmp.path().join("split")), None).unwrap_err();
        assert_eq!(files(&out), released);
        assert!(!out.private(EARLIER).exists());
        // Its last line says whose proof that is.
        assert_eq!(
            crate::advice::lines(&e).pop().unwrap(),
            format!(
                "earlier proof: `{}` was not changed: it holds the COMPRESS proof of an earlier \
                 run, not of this command",
                out.public.display()
            )
        );
        // A file this tool did not write: refused for it, before the stored split is read, and
        // the file and the proof are left.
        std::fs::write(out.public("notes.txt"), b"not a proof's").unwrap();
        let e = super::aggregate_cmd(args(&tmp.path().join("split")), None).unwrap_err();
        refused_for(
            &e,
            "holds files that are not a proof's (\"notes.txt\"): move them out of it before \
             `aggregate`",
        );
        assert_eq!(files(&out).len(), released.len() + 1);
        assert!(!out.private(EARLIER).exists());
        // Refused from its flags (here --gpu in a build without `cuda`, or its absence in one
        // with it): before `public/` is looked at.
        let out = earlier("flags");
        std::fs::create_dir_all(out.private("split")).unwrap();
        std::fs::write(out.private("split").join(crate::split::PLAN), b"{}").unwrap();
        let wrong_flag = super::StoredArgs {
            gpu: !cfg!(feature = "cuda"),
            ..args(&tmp.path().join("flags"))
        };
        let e = super::aggregate_cmd(wrong_flag, None).unwrap_err();
        assert!(format!("{e:#}").contains("--gpu"), "{e:#}");
        assert_eq!(files(&out), released);
        // No stored split: refused, and nothing is touched.
        let out = earlier("unsplit");
        let e = super::aggregate_cmd(args(&tmp.path().join("unsplit")), None).unwrap_err();
        refused_for(&e, "no checked split here");
        assert_eq!(files(&out), released);
    }

    #[test]
    fn default_concurrency_by_memory() {
        // Thresholds at 2^23: the peak with one more chunk in flight, plus the headroom.
        let got = [0, 24, 128, 157, 158, 220, 221, 283, 284, 920]
            .map(|g| super::default_concurrency(g, 23));
        assert_eq!(got, [1, 1, 1, 1, 2, 2, 3, 3, 4, 4]);
        let got = [126, 127, 181, 182, 237].map(|g| super::default_concurrency(g, 22));
        assert_eq!(got, [1, 2, 2, 3, 4]);
    }

    /// With `--gpu` no figure is taken from the host's RAM, and the `settings:` line names none.
    /// The flag and the variable are read the same in every build.
    #[test]
    fn concurrency_is_the_users_or_on_a_cpu_what_fits() {
        use super::*;
        let n = std::num::NonZeroUsize::new;
        let of = |flag: usize, variable: Option<&str>, gpu| {
            concurrency_of(n(flag), variable, gpu, 920, 23).unwrap()
        };
        for gpu in [true, false] {
            assert_eq!(of(3, None, gpu), (n(3), "3".to_string()));
            assert_eq!(of(3, Some("2"), gpu), (n(3), "3".to_string()));
            let said = "2 (PROVE_CONCURRENCY)".to_string();
            assert_eq!(of(0, Some(" 2 "), gpu), (n(2), said));
            for bad in ["0", "", "two"] {
                let e = concurrency_of(None, Some(bad), gpu, 920, 23).unwrap_err();
                assert_eq!(advice::kind_of(&e), Kind::Usage, "{bad}");
            }
        }
        assert_eq!(of(0, None, true), (None, String::new()));
        let said = "4 (for 920 GiB RAM)".to_string();
        assert_eq!(of(0, None, false), (n(4), said));
        for (flag, gpu) in [(3, true), (0, true), (3, false), (0, false)] {
            let line = How::resolve(gpu, n(flag), None, None, None).unwrap().line;
            assert_eq!(line.contains("concurrency"), !gpu, "{line}");
        }
    }

    /// `prove-leaf` and `aggregate` write into `private/` of a directory that may have been
    /// copied from another machine: they close it to other users first, as `prove` does.
    #[test]
    #[cfg(unix)]
    fn a_stored_split_is_opened_with_private_closed() {
        use std::os::unix::fs::PermissionsExt;
        let tmp = tempfile::tempdir().unwrap();
        let private = tmp.path().join("private");
        std::fs::create_dir_all(private.join("split")).unwrap();
        std::fs::set_permissions(&private, std::fs::Permissions::from_mode(0o755)).unwrap();
        let args = super::StoredArgs {
            out: tmp.path().into(),
            gpu: false,
            concurrency: None,
            emulation_workers: None,
            chunk_size_log2: None,
            faults: vec![],
        };
        // Nothing is stored here, so the split is refused: the directory is closed all the same.
        assert!(args.open().is_err());
        let mode = std::fs::metadata(&private).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o700);
    }

    #[test]
    fn small_hosts_get_the_smaller_chunk() {
        let k = super::default_chunk_log2;
        let small = if cfg!(feature = "cuda") { 23 } else { 22 };
        assert_eq!(
            [k(0), k(24), k(94), k(95), k(920)],
            [23, small, small, 23, 23]
        );
    }

    /// A stored split is proved at the chunk size it was planned at, whatever this host's RAM
    /// would choose, unless the command says another.
    #[test]
    fn a_stored_split_keeps_the_chunk_size_of_its_plan() {
        let dir = tempfile::tempdir().unwrap();
        let plan = |text: &str| std::fs::write(dir.path().join(crate::split::PLAN), text).unwrap();
        assert_eq!(super::planned_chunk_log2(dir.path()), None);
        for (text, planned) in [
            (r#"{"chunk_log2": 22, "leaves": []}"#, Some(22)),
            (r#"{"chunk_log2": 23}"#, Some(23)),
            (r#"{"chunk_log2": 21}"#, None),
            (r#"{"leaves": []}"#, None),
            ("not a plan", None),
        ] {
            plan(text);
            assert_eq!(super::planned_chunk_log2(dir.path()), planned, "{text}");
        }
        let how = |flag, planned| super::How::resolve(false, None, None, flag, planned).unwrap();
        for planned in [22, 23] {
            let from_plan = how(None, Some(planned));
            assert_eq!(from_plan.chunk_log2, planned);
            assert!(
                from_plan.line.contains("(the plan's)"),
                "{}",
                from_plan.line
            );
        }
        let asked = how(Some(22), Some(23));
        assert_eq!(asked.chunk_log2, 22);
        assert!(!asked.line.contains("plan"), "{}", asked.line);
        assert!(!how(None, None).line.contains("plan"));
    }

    /// Where [`the_native_check_of_a_fixture`] finds its input.
    const FIXTURE_INPUT: &str = "PICO_LEAN_FIXTURE_INPUT";

    /// The child of the test below: the native check of `prove` over the input in that directory,
    /// in a process of its own, because the heap model counts for the whole process.
    #[test]
    #[ignore = "the child of the_estimate_follows_the_guest, which starts it"]
    fn the_native_check_of_a_fixture() {
        let Some(dir) = std::env::var_os(FIXTURE_INPUT).map(std::path::PathBuf::from) else {
            return;
        };
        let checker = crate::checker::Checker::Nanoda;
        let [export, request, witness] =
            ["export", "request", "witness"].map(|name| dir.join(name));
        crate::precheck::check_in_process(&export, &request, &witness, 0, checker, None).unwrap();
    }

    /// Exports of this repository and their target, with the cycles the estimate gave for the run
    /// when its constants were fitted, in percent of the cycles the guest ran. In `Eval` nearly
    /// all of the check is reduction, in `Str` it is loading the export.
    const FIXTURES: [(&str, &str, f64); 2] = [
        ("Eval", "Priv.target", 101.0),
        ("Str", "Priv.target", 110.0),
    ];

    /// The estimate is made from what the native check asks of the allocator, and the guest's
    /// cost is what it stands for. A change of the checker can move the one and leave the
    /// other: then the estimate is off for every proof, and nothing but this test notices. It
    /// holds the two together, on the guest this program embeds.
    #[test]
    #[cfg_attr(
        not(pico_lean_embedded_elf),
        ignore = "needs the guest ELFs (guest/elf), which this build does not embed"
    )]
    #[cfg_attr(
        debug_assertions,
        ignore = "emulates the guest: run it with cargo test --release"
    )]
    fn the_estimate_follows_the_guest() {
        use crate::{
            checker::Checker,
            rows,
            stmt::{self, GuestRequest, PublicEnvTree},
        };
        /// How far a fixture may move from its percentage, in percent of it.
        const TOLERANCE: f64 = 15.0;
        let fixtures = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../guest/statement/tests/split"
        );
        let elf = Checker::Nanoda.load_elf(None).unwrap();
        let mut report = String::new();
        let mut off = false;
        for (name, target, fitted) in FIXTURES {
            // Private: what is declared under `Priv`. Everything else is the public environment.
            let export = std::fs::read(format!("{fixtures}/{name}.ndjson")).unwrap();
            let env = stmt::pubenv::build_public_env_with(&export, None, false).unwrap();
            let leaves = env.tree.leaves().iter();
            let public = leaves.filter(|l| !l.name.split('.').any(|part| part == "Priv"));
            let tree = PublicEnvTree::new(public.cloned().collect()).unwrap();
            let guest = stmt::pubenv::prune_for_guest(&export, &tree).unwrap();
            let request = GuestRequest {
                target: target.into(),
                axiom_whitelist: env.whitelist,
                public_env_root: tree.root(),
            };
            let input =
                stmt::guest_input_elements(&[7; 32], &request, &guest.export, &guest.witness)
                    .unwrap();
            let dir = tempfile::tempdir().unwrap();
            for (file, bytes) in ["request", "export", "witness"].iter().zip(&input[1..]) {
                std::fs::write(dir.path().join(file), bytes).unwrap();
            }
            let child = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "--ignored", "--nocapture"])
                .arg("prove::tests::the_native_check_of_a_fixture")
                .env(FIXTURE_INPUT, dir.path())
                .output()
                .unwrap();
            let printed = String::from_utf8_lossy(&child.stdout);
            let figures = printed.lines().find(|line| line.starts_with("heap_peak="));
            let estimate = figures
                .and_then(crate::precheck::Estimate::parse)
                .unwrap_or_else(|| panic!("{name}: {}", String::from_utf8_lossy(&child.stderr)));
            let export_bytes = input[2].len() as u64;
            let predicted = super::predicted_cycles_for(Checker::Nanoda, &estimate, export_bytes);
            let counters = std::num::NonZeroUsize::new(2).unwrap();
            for chunk_log2 in [23, 22] {
                let band = super::band_of(Checker::Nanoda, &estimate, export_bytes, chunk_log2);
                let run = rows::execute(&elf, &input, 1 << chunk_log2, counters, None).unwrap();
                let rows = run.rows.unwrap();
                let percent = predicted as f64 * 100.0 / run.cycles as f64;
                let moved = (percent / fitted - 1.0) * 100.0;
                off |= moved.abs() > TOLERANCE || rows > band.high;
                report += &format!(
                    "\n{name}, 2^{chunk_log2}: {predicted} cycles predicted and {} run, {percent:.0}% \
                     where the fit had {fitted:.0}% ({moved:+.0}%, allowed {TOLERANCE}%); \
                     {rows} units of global rows, estimated at most {}",
                    run.cycles, band.high
                );
            }
        }
        println!("{report}");
        assert!(
            !off,
            "the estimate no longer follows the guest: the checker's use of the allocator has \
             changed, or its cost in the guest. The estimate has to be fitted again on runs of \
             the present guests: CYCLES_PER_CHECK_BYTE, CYCLES_PER_CHECK_REQUEST, \
             CYCLES_PER_EVAL_STEP and CYCLES_PER_EXPORT_BYTE (cutter.rs), the ranges of \
             rows::NANODA_GUEST, and then the percentages of FIXTURES. Until then a proof over \
             the limit of one proof can be proved in one run without a count, and fails at its \
             end.{report}"
        );
    }

    #[test]
    fn estimate_uses_the_export_size_and_excludes_loading_allocations() {
        use crate::checker::Checker;
        let e = crate::precheck::Estimate {
            heap_peak: 78_192,
            bytes: 88_839,
            requests: 527,
            load_bytes: 75_864,
            load_requests: 422,
            eval_steps: 405,
        };
        let model = crate::cutter::CostModel::default();
        assert_eq!(
            super::predicted_cycles_for(Checker::Nanoda, &e, 901),
            model.loading(901) + model.checking_with_steps(12_975, 105, 405),
        );
        let legacy = crate::cutter::CostModel::without_eval_steps();
        let e_both = crate::precheck::Estimate { eval_steps: 0, ..e };
        assert_eq!(
            super::predicted_cycles_for(Checker::Both, &e_both, 901),
            legacy.loading(901) + legacy.checking(12_975, 105),
        );
        assert_eq!(super::millions(2_442_315), "2.4M");
        assert_eq!(super::millions(196_797_808), "196.8M");
        assert_eq!(super::millions(2_807_482_894), "2.8G");
        assert_eq!(super::minutes(1), "1 min");
    }

    /// A `prove` that may plan a split is refused over the leaf proofs of an earlier run before
    /// it touches anything: `public/` keeps the proof it holds.
    #[test]
    fn prove_is_refused_over_leaf_proofs_before_anything_is_touched() {
        use crate::layout::{Layout, PROOF};
        let tmp = tempfile::tempdir().unwrap();
        let out = Layout::new(tmp.path());
        out.create().unwrap();
        std::fs::write(out.public(PROOF), b"of the earlier run").unwrap();
        let root = out
            .private("split")
            .join("leaf-000000-000001")
            .join(crate::splitprove::ROOT);
        std::fs::create_dir_all(root.parent().unwrap()).unwrap();
        std::fs::write(&root, b"a leaf proof").unwrap();
        let args = |split| super::ProveArgs {
            file: Some("nowhere/MyProof.lean".into()),
            theorem: "Foo.t".into(),
            challenge: "nowhere/Challenge.lean".into(),
            project: None,
            out: tmp.path().into(),
            gpu: false,
            elf: None,
            checker: crate::checker::Checker::Nanoda,
            env_args: Default::default(),
            execute_only: false,
            wrap: None,
            export: None,
            skip_precheck: false,
            precheck_timeout: std::num::NonZeroU64::MIN,
            ignore_heap_estimate: false,
            split,
            split_cycles: None,
            split_heap_mib: None,
            no_overlap: false,
            faults: vec![],
            concurrency: None,
            threads: None,
            emulation_workers: None,
            chunk_size_log2: None,
        };
        // In every mode: a run that plans no split (`--split never`, and `None`, which is
        // `--checker both`) removes the stored split of an earlier run as well.
        use super::SplitMode::{Always, Auto, Never};
        for split in [Some(Auto), Some(Always), Some(Never), None] {
            let checker = match split {
                Some(_) => crate::checker::Checker::Nanoda,
                None => crate::checker::Checker::Both,
            };
            let refused = super::run(super::ProveArgs {
                checker,
                ..args(split)
            });
            let e = format!("{:#}", refused.unwrap_err());
            assert!(e.contains("holds the proof of 1 leaf(s)"), "{e}");
            assert!(e.contains("prove-leaf"), "{e}");
        }
        assert_eq!(
            std::fs::read(out.public(PROOF)).unwrap(),
            b"of the earlier run"
        );
        assert!(root.is_file());
    }

    /// The prompt and the declaration's name that a refused run left are removed by the next
    /// `prove` on the directory, whatever refuses that one: here the leaf proofs of an earlier
    /// run, and the flags.
    #[test]
    fn a_refused_prove_removes_what_the_last_refused_run_left() {
        use crate::{
            advice::{self, Kind},
            layout::Layout,
        };
        let tmp = tempfile::tempdir().unwrap();
        let out = Layout::new(tmp.path());
        out.create().unwrap();
        let root = out
            .private("split")
            .join("leaf-000000-000001")
            .join(crate::splitprove::ROOT);
        std::fs::create_dir_all(root.parent().unwrap()).unwrap();
        std::fs::write(&root, b"a leaf proof").unwrap();
        let left = [
            out.private(advice::PROMPT_FILE),
            out.private(advice::REFUSED_DECLARATION),
        ];
        // `--split never` with a leaf's budget: refused from its flags, once nothing comes
        // before them.
        let args = || super::ProveArgs {
            file: Some("nowhere/MyProof.lean".into()),
            theorem: "Foo.t".into(),
            challenge: "nowhere/Challenge.lean".into(),
            project: None,
            out: tmp.path().into(),
            gpu: false,
            elf: None,
            checker: crate::checker::Checker::Nanoda,
            env_args: Default::default(),
            execute_only: false,
            wrap: None,
            export: None,
            skip_precheck: false,
            precheck_timeout: std::num::NonZeroU64::MIN,
            ignore_heap_estimate: false,
            split: Some(super::SplitMode::Never),
            split_cycles: std::num::NonZeroU64::new(1_000_000),
            split_heap_mib: None,
            no_overlap: false,
            faults: vec![],
            concurrency: None,
            threads: None,
            emulation_workers: None,
            chunk_size_log2: None,
        };
        // The same command twice: refused over the leaf proof while it is there, in every
        // mode, and the proof is left; then, without one, from its flags.
        for (leaf_proof, kind) in [(true, Kind::LeafProofsKept), (false, Kind::Usage)] {
            if !leaf_proof {
                std::fs::remove_file(&root).unwrap();
            }
            for file in &left {
                std::fs::write(file, "of the last refused run\n").unwrap();
            }
            let e = super::run(args()).unwrap_err();
            assert_eq!(advice::kind_of(&e), kind, "{e:#}");
            for file in &left {
                assert!(!file.exists(), "{}", file.display());
            }
            assert_eq!(root.is_file(), leaf_proof);
        }
    }

    /// A check that stops on one declaration over the whole heap without the declaration's
    /// index, or with one the export has no name for, names no file: the advice then says
    /// that the declaration could not be named, and sends its reader to no file.
    #[test]
    fn an_over_heap_declaration_without_a_name_is_not_pointed_at() {
        use crate::{
            advice::{self, Kind},
            layout::Layout,
        };
        let tmp = tempfile::tempdir().unwrap();
        let out = Layout::new(tmp.path());
        out.create().unwrap();
        let nowhere = std::path::Path::new("nowhere");
        let refused = super::Refused {
            guest_export: b"",
            export_bin: nowhere,
            request_bin: nowhere,
            witness_bin: nowhere,
            out: &out,
            limit: std::time::Duration::from_secs(1),
        };
        for at in [None, Some(7)] {
            let alone = crate::precheck::OneDeclarationOverHeap {
                needs: 3 << 30,
                heap: 2 << 30,
                at,
            };
            let e = super::explain_refusal(alone.into(), &refused, false);
            assert_eq!(advice::kind_of(&e), Kind::OneDeclarationHeap);
            assert!(!out.private(advice::REFUSED_DECLARATION).exists());
            let text = format!("{e:#}");
            assert!(!text.contains("named in"), "{text}");
            let what = &advice::lines(&e)[0];
            assert!(
                what.starts_with("what to do: this run could not name the declaration"),
                "{what}"
            );
        }
    }

    #[test]
    fn overlap_resource_planner_falls_back_on_small_hosts_and_honors_no_overlap() {
        // 16-thread / 64 GiB researcher machine falls back to sequential count -> prove_leaves
        // so counting runs at full concurrency without stacking GPU prover + emulator RAM.
        let small = super::plan_overlap_resources(16, 64, true, 1, 1, false, false);
        assert_eq!(small.gpu_groups, 0);
        assert_eq!(small.counting_threads, 16);
        assert_eq!(small.counting_mem_gib, 64);

        // 8-thread / 128 GiB machine also falls back when CPU threads are below threshold.
        let few_threads = super::plan_overlap_resources(8, 128, true, 1, 1, false, false);
        assert_eq!(few_threads.gpu_groups, 0);

        // 32-thread / 128 GiB single-GPU host overlaps cleanly (10 GPU threads, 22 counting
        // threads, 80 GiB counting RAM -> 4 concurrent 4-worker emulations).
        let mid = super::plan_overlap_resources(32, 128, true, 1, 1, false, false);
        assert_eq!(mid.gpu_groups, 1);
        assert_eq!(mid.gpu_threads_total, 10);
        assert_eq!(mid.counting_threads, 22);
        assert_eq!(mid.counting_mem_gib, 80);

        // 124-thread / 920 GiB 4-GPU host (1x4 card group) scales the 4-GPU worker to 44 threads
        // (~11 threads/GPU) instead of capping at 1-GPU's 24 threads.
        let four_gpu = super::plan_overlap_resources(124, 920, false, 1, 4, false, false);
        assert_eq!(four_gpu.gpu_groups, 1);
        assert_eq!(four_gpu.gpu_threads_total, 44);
        assert_eq!(four_gpu.counting_threads, 80);
        assert_eq!(four_gpu.counting_mem_gib, 840);

        // 124-thread / 920 GiB 8-GPU host (2x4 card groups) reserves 41 threads per 4-GPU group
        // (82 total) and leaves 42 threads (10 concurrent 4-worker emulations) for Stage B.
        let large = super::plan_overlap_resources(124, 920, false, 2, 8, false, false);
        assert_eq!(large.gpu_groups, 2);
        assert_eq!(large.gpu_threads_total, 82);
        assert_eq!(large.counting_threads, 42);
        assert_eq!(large.counting_mem_gib, 760);

        // `--no-overlap` explicitly disables overlap even on a large server or under pretend cards.
        let disabled = super::plan_overlap_resources(124, 920, false, 2, 8, true, true);
        assert_eq!(disabled.gpu_groups, 0);
        assert_eq!(disabled.counting_threads, 124);
    }
}
