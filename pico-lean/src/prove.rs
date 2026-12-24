//! `pico-lean prove`: Lean build and export, native precheck, then a whitelist-mode Pico
//! proof to COMPRESS or a wrap bundle for gnark (Groth16 or PLONK).

use std::path::{Path, PathBuf};

use anyhow::{bail, ensure, Context, Result};
use pico_prover::{Phase, Prover, Stdin};
use pico_vm::emulator::riscv::record::{gpu_memory_tier_from_env, GpuMemoryTier};

use crate::{
    checker::Checker,
    heapsim,
    layout::{self, Layout},
    lean::{self, Toolchain},
    plonk, precheck, public, rows, safety, split,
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
    /// Always several parts (testing).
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
fn host_mem_gib() -> u64 {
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
/// fix the thread pool, and hold `--gpu` to the build.
fn setup(threads: Option<std::num::NonZeroUsize>, gpu: bool) -> Result<()> {
    safety::refuse_debug_env(std::env::vars_os())?;
    // Before anything touches rayon, or the global pool is already fixed.
    if let Some(n) = threads {
        rayon::ThreadPoolBuilder::new()
            .num_threads(n.get())
            .build_global()
            .context("--threads: setting up the thread pool")?;
    }
    check_gpu(gpu)
}

/// The memory knobs of a proof, from the flags, `PROVE_CONCURRENCY` and the host's RAM.
struct How {
    mem_gib: u64,
    chunk_log2: u8,
    concurrency: std::num::NonZeroUsize,
    workers: Option<std::num::NonZeroUsize>,
    /// The `settings:` line.
    line: String,
}

impl How {
    /// `planned`: the chunk size a stored split was planned at. Its leaves were counted at
    /// that size and are proved only at it, so it comes before this host's default.
    fn resolve(
        concurrency: Option<std::num::NonZeroUsize>,
        emulation_workers: Option<std::num::NonZeroUsize>,
        chunk_size_log2: Option<u8>,
        planned: Option<u8>,
    ) -> Result<Self> {
        let mem_gib = host_mem_gib();
        let chunk_log2 = chunk_size_log2
            .or(planned)
            .unwrap_or_else(|| default_chunk_log2(mem_gib));
        let (concurrency, origin) = match (concurrency, std::env::var("PROVE_CONCURRENCY")) {
            (Some(n), _) => (n, String::new()),
            // The SDK always passes its own concurrency down, so the variable is applied here.
            (None, Ok(v)) => {
                let n: std::num::NonZeroUsize = v.trim().parse().with_context(|| {
                    format!("PROVE_CONCURRENCY=`{v}` is not a positive integer")
                })?;
                (n, " (PROVE_CONCURRENCY)".to_string())
            }
            (None, Err(_)) => {
                let n = default_concurrency(mem_gib, chunk_log2);
                (
                    std::num::NonZeroUsize::new(n).unwrap(),
                    format!(" (for {mem_gib} GiB RAM)"),
                )
            }
        };
        let workers = match emulation_workers {
            Some(n) => Some(n),
            None if mem_gib < 32 => std::num::NonZeroUsize::new(2),
            None => None,
        };
        let line = format!(
            "settings: concurrency {concurrency}{origin}, chunk size 2^{chunk_log2}{}, threads {}, emulation workers {}",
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
        if proving && !cfg!(feature = "cuda") {
            let peak = cpu_peak_gib(self.chunk_log2, self.concurrency.get());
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
        ensure!(
            faults.is_empty(),
            "--fault needs a build with the `test-faults` feature"
        );
        Ok((RootFaults::default(), Unchecked::default()))
    }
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
    ensure!(
        !elf,
        "--elf names the single-run guest; a proof made in several parts uses the leaf and \
         aggregator programs embedded in this pico-lean. Nothing was proved"
    );
    Ok(())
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

pub fn run(mut a: ProveArgs) -> Result<()> {
    setup(a.threads, a.gpu)?;
    // From here on `a.split` is what decides, given or not.
    a.split = chosen_split(a.split, a.checker);
    // A run that may plan a split would clear the leaf proofs an earlier run left here. Asked
    // before `public/` is emptied and before the export, not where the plan starts.
    if matches!(a.split, Some(SplitMode::Auto | SplitMode::Always)) {
        split::refuse_over_leaf_proofs(&Layout::new(&a.out).private("split"))?;
    }
    #[cfg(not(feature = "test-faults"))]
    ensure!(
        a.faults.is_empty(),
        "--fault needs a build with the `test-faults` feature"
    );
    #[cfg(feature = "test-faults")]
    let no_expect = crate::witness::faults::no_expect(&a.faults);
    #[cfg(not(feature = "test-faults"))]
    let no_expect = false;
    // Without an expected statement there is nothing for the precheck or a proof to match.
    ensure!(
        !no_expect || (a.execute_only && a.skip_precheck),
        "--fault no-expect: needs --execute-only and --skip-precheck"
    );
    // What cannot go with a proof made in several parts is known from the flags alone: said
    // before the export, the keys and every check.
    let elf_unused_by_a_split = a.elf_unused_by_a_split();
    if a.split == Some(SplitMode::Always) {
        not_with_a_split(elf_unused_by_a_split)?;
    }
    // The budgets of a leaf mean nothing to a run that makes no leaves.
    ensure!(
        matches!(a.split, Some(SplitMode::Auto | SplitMode::Always))
            || (a.split_cycles.is_none() && a.split_heap_mib.is_none()),
        "--split-cycles and --split-heap-mib are the budgets of a leaf, and this run makes no \
         leaves (--split never and --checker both make none)"
    );

    let anchor = a.file.as_deref().unwrap_or(&a.challenge);
    let project = lean::find_project(anchor, a.project.as_deref())?;
    let tc = Toolchain::locate(&project)?;
    let mut out = Layout::new(&a.out);
    out.create()?;
    let wrap = a
        .wrap
        .take()
        .map(|opts| opts.prepare(&out.public))
        .transpose()?;
    // Whatever is in public/ at the end is handed to the verifier, so it starts empty in every
    // mode (the files of an earlier run were just removed).
    out.require_empty_public()?;

    // The private export: the proof module's target and everything it uses.
    let export_path = out.private("export.ndjson");
    match (&a.export, &a.file) {
        (Some(given), _) => {
            std::fs::copy(given, &export_path).with_context(|| format!("`{}`", given.display()))?;
        }
        (None, Some(file)) => {
            let module = lean::module_name(&project, file)?;
            eprintln!(
                "building and exporting `{}` from module {module}",
                a.theorem
            );
            tc.lake_build(
                &project,
                std::slice::from_ref(&module),
                &out.private("lake.log"),
                false,
            )?;
            tc.export(
                &project,
                &[module],
                std::slice::from_ref(&a.theorem),
                &export_path,
            )
            .map_err(|e| {
                private_error("exporting the proof failed", e, &out.private("export.log"))
            })?;
        }
        (None, None) => bail!("give the proof file, or --export"),
    }
    let export = read_export(&export_path)?;

    let challenge = (!no_expect)
        .then(|| {
            public::export_challenge(
                &project,
                &tc,
                &a.challenge,
                &a.theorem,
                &out.private("challenge.ndjson"),
                &out.private("lake-challenge.log"),
            )
        })
        .transpose()?;
    let env = public::public_env(&project, &tc, &a.challenge, &a.env_args)?;
    let expected = challenge
        .map(|c| public::expected_statement(&c, &a.theorem, &env))
        .transpose()?
        .map(|s| a.checker.stamp(s));

    // The full closure is pruned to what the guest needs: public declarations become Merkle
    // members, private ones keep their records (host side, untrusted).
    #[allow(unused_mut)]
    let mut tree = env.tree()?;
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
    let (guest_export, mut witness) = match bypass {
        Some(b) => b,
        None => {
            let pruned = stmt::pubenv::prune_for_guest(&export, &tree).map_err(|e| {
                private_error(
                    "the private export cannot be split for the guest",
                    e,
                    &out.private("prune.log"),
                )
            })?;
            (pruned.export, pruned.witness)
        }
    };
    let guest_export_path = out.private("guest-export.ndjson");
    std::fs::write(&guest_export_path, &guest_export)?;
    #[allow(unused_mut)]
    let mut request = GuestRequest {
        target: a.theorem.clone(),
        axiom_whitelist: env.axiom_whitelist.clone(),
        public_env_root,
    };
    #[cfg(feature = "test-faults")]
    for f in &a.faults {
        crate::witness::faults::apply(f, &export, &tree, &mut request, &mut witness)?;
        eprintln!("test fault applied: {f}");
    }

    // Fresh per proof, never written anywhere: it keeps the trace commitments from confirming a
    // guessed proof.
    let mut salt = [0u8; 32];
    getrandom::getrandom(&mut salt).map_err(|e| anyhow::anyhow!("OS RNG: {e}"))?;
    let elements =
        stmt::guest_input_elements(&salt, &request, &guest_export, &witness).map_err(|e| {
            private_error(
                "the guest export cannot be encoded",
                e,
                &out.private("encode.log"),
            )
        })?;
    let (request_path, guest_bin_path, witness_path) = (
        out.private("request.bin"),
        out.private("guest-export.bin"),
        out.private("witness.bin"),
    );
    std::fs::write(&request_path, &elements[1])?;
    std::fs::write(&guest_bin_path, &elements[2])?;
    std::fs::write(&witness_path, &elements[3])?;

    let elf = a.checker.load_elf(a.elf.as_deref())?;
    if a.elf.is_some() {
        a.checker.refuse_the_other_guest(&elf)?;
    }
    let how = How::resolve(a.concurrency, a.emulation_workers, a.chunk_size_log2, None)?;
    let chunk_log2 = how.chunk_log2;
    if a.split.is_some() {
        ensure!(
            a.checker == Checker::Nanoda,
            "--split is for the default checker: a proof made in several parts is checked by \
             nanoda alone, and `--checker both` has no leaf or aggregator"
        );
    }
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
    let mut split_reason = None;
    if a.skip_precheck {
        ensure!(
            a.split != Some(SplitMode::Always),
            "--split always needs the native check: leave out --skip-precheck"
        );
        eprintln!("warning: --skip-precheck: going to the guest without the native check");
    } else if a.split == Some(SplitMode::Always) {
        split_reason = Some("--split always");
    } else if let Some(mode) = a.split {
        eprintln!("native precheck (nanoda, same checker as the guest)");
        let heap = heapsim::guest_heap_bytes(&elf)?;
        let expected = expected.as_ref().context("no expected statement")?;
        let limit = if a.ignore_heap_estimate { 0 } else { heap };
        let outcome = precheck::run(
            precheck::Input {
                export: &guest_bin_path,
                request: &request_path,
                witness: &witness_path,
            },
            expected,
            limit,
            a.checker,
            &out.private("precheck.log"),
            std::time::Duration::from_secs(a.precheck_timeout.get()),
        )
        .map_err(|e| explain_refusal(e, &refused, false))?;
        if mode == SplitMode::Never {
            // One run or none: a check over the heap is an error.
            outcome.in_one_run(limit)?;
        }
        let too_large =
            one_run_does_not_fit(&outcome, elements[2].len() as u64, chunk_log2, choice_limit);
        if let precheck::Outcome::Passed(estimate) = &outcome {
            report_estimate(
                estimate,
                elements[2].len() as u64,
                heap,
                chunk_log2,
                !a.execute_only,
                wrap.as_ref().map(wrap::Plan::system),
            );
        }
        let (reason, warning) = split_decision(mode, too_large);
        if mode == SplitMode::Auto {
            let export_bytes = elements[2].len() as u64;
            eprintln!(
                "{}",
                choice_line(
                    &outcome,
                    heap,
                    export_bytes,
                    chunk_log2,
                    choice_limit,
                    reason
                )
            );
        }
        split_reason = reason;
        if let Some(warning) = warning {
            eprintln!("{warning}");
        }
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
        let outcome = precheck::run(
            precheck::Input {
                export: &guest_bin_path,
                request: &request_path,
                witness: &witness_path,
            },
            expected,
            limit,
            a.checker,
            &out.private("precheck.log"),
            std::time::Duration::from_secs(a.precheck_timeout.get()),
        )
        .map_err(|e| explain_refusal(e, &refused, false))?;
        // This path has no way to several parts: what does not fit one run is refused here,
        // before any work, and not at the end of a proof.
        let estimate = one_run_or_nothing(
            outcome,
            limit,
            elements[2].len() as u64,
            chunk_log2,
            choice_limit,
        )?;
        report_estimate(
            &estimate,
            elements[2].len() as u64,
            heap,
            chunk_log2,
            !a.execute_only,
            wrap.as_ref().map(wrap::Plan::system),
        );
    }
    if let Some(reason) = split_reason {
        // With `--split auto` only the precheck says that the proof takes several parts: said
        // here, before the leaves are checked and run in the emulator, which can take hours.
        not_with_a_split(elf_unused_by_a_split).with_context(|| several_parts(reason))?;
        eprintln!("checking the proof in several parts: {reason}");
        let expected = expected.as_ref().context("no expected statement")?;
        #[cfg(feature = "test-faults")]
        let (cuts, corrupt_leaf, by_lookups) = (
            crate::witness::faults::split_at(&a.faults)?,
            crate::witness::faults::leaf_witness_flip(&a.faults)?,
            !a.faults.iter().any(|f| f == "split-whole-reach:"),
        );
        #[cfg(not(feature = "test-faults"))]
        let (cuts, corrupt_leaf, by_lookups) = (None, None, true);
        let jobs = a.threads.map_or_else(
            || std::thread::available_parallelism().map_or(1, |n| n.get().min(8)),
            |n| n.get(),
        );
        // Every leaf's guest is run in the emulator, which counts its global rows exactly: in a
        // dry run to show them, and before the leaves are proved so that none is proved over
        // the limit of one proof. The leaf guest is the embedded one.
        let leaf_elf = crate::vkey::Program::Leaf.embedded_elf().ok();
        let emulated = match leaf_elf {
            Some(_) => {
                let counters = EMULATION_ROW_COUNTERS.min(jobs).max(1);
                let at_once = emulations_at_once(how.mem_gib, jobs);
                let tier = planning_tier();
                eprintln!(
                    "each leaf's guest is run in the emulator, for its exact count of global \
                     rows on GPU cards of the {} GB tier (PICO_GPU_MEM={}gb counts for {}): \
                     {at_once} at a time, {counters} row counter(s) each",
                    crate::leaf::tier_gb(tier),
                    crate::leaf::tier_gb(other_tier(tier)),
                    match tier {
                        GpuMemoryTier::Tier32GB => "cards under 30 GiB",
                        GpuMemoryTier::Tier24GB => "cards of 30 GiB or more",
                    }
                );
                Some(crate::leaf::Emulated::new(
                    std::env::current_exe()?,
                    out.private("split"),
                    chunk_log2,
                    std::num::NonZeroUsize::new(counters).expect("at least one"),
                    std::num::NonZeroUsize::new(at_once).expect("at least one"),
                    tier,
                ))
            }
            None => {
                eprintln!(
                    "the leaf guest is not built into this pico-lean: no leaf is run in the \
                     emulator, and the global rows of the leaves stay estimates"
                );
                None
            }
        };
        let checked = split::run(&split::RunArgs {
            dir: &out.private("split"),
            export_bin: &guest_bin_path,
            request_bin: &request_path,
            witness_bin: &witness_path,
            guest_export: &guest_export,
            binary_len: elements[2].len() as u64,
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
            cuts,
            corrupt_leaf,
        })
        .map_err(|e| explain_refusal(e, &refused, true))?;
        let parts = checked.leaves.len();
        if !a.execute_only {
            // The proofs of a split: every leaf from the input its native check was given,
            // then the aggregator over the leaves' roots, read back from their files.
            let (root_faults, unchecked) = split_faults(&a.faults)?;
            let dir = out.private("split");
            how.announce(true);
            let system = wrap.as_ref().map(wrap::Plan::system);
            warn_of_plonk_memory(system, how.mem_gib);
            eprintln!("{}", proving_plan(parts, &dir, &a.out, system));
            let term = safety::Terminal::stderr()?;
            let settings = how.split(unchecked);
            splitprove::prove_leaves(&checked, &dir, &settings, None, &term)?;
            // The wrap, where one was asked for, is of the aggregator's proof: the leaves are
            // proved as they are without one.
            let proof =
                splitprove::aggregate(&checked, &dir, &settings, &root_faults, &term, wrap)?;
            return finish_split(&mut out, proof, expected, parts);
        }
        // `--execute-only`: every leaf's guest has run in the emulator where the leaf guest is
        // built in. The aggregator's guest is run where the proofs are made.
        let committed = checked.statement.encode();
        out.write_public(layout::COMMITTED, &committed)?;
        out.write_public(
            layout::STATEMENT_JSON,
            statement_text(&checked.statement, None)?,
        )?;
        out.require_exactly(false)?;
        let emulated = checked
            .leaves
            .iter()
            .filter(|l| l.counted.is_some())
            .count();
        eprintln!(
            "the aggregator guest was not executed. To prove this split as it is stored: \
             `pico-lean prove-leaf {out_dir}` (all leaves, or --leaf N for one), then \
             `pico-lean aggregate {out_dir}`",
            out_dir = a.out.display()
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
    let mut stdin = Stdin::new();
    for e in &elements {
        stdin.write_bytes(e);
    }
    // Whitelist mode is mandatory: only its proofs verify outside this process. It also fixes the
    // stacked height, so concurrency and the chunk size are the memory knobs.
    let mut builder = Prover::builder(&elf)
        .shipped_whitelist()
        .chunk_size(1 << chunk_log2)
        .concurrency(how.concurrency);
    if let Some(n) = how.workers {
        builder = builder.emulation_workers(n);
    }
    how.announce(!a.execute_only);
    warn_of_plonk_memory(wrap.as_ref().map(wrap::Plan::system), how.mem_gib);
    let log = out.private("prove.log");

    if a.execute_only {
        eprintln!(
            "executing the guest (no proof); guest output goes to {}",
            log.display()
        );
        let execution = {
            let _quiet = safety::Redirect::to_file(&log)?;
            builder.execute_chunked(stdin)
        };
        let execution = execution.map_err(|e| guest_failed(e, &log))?;
        eprintln!(
            "executed: {} cycle(s) in {} chunk(s)",
            execution.cycles, execution.chunks
        );
        ensure!(
            !execution.committed_bytes.is_empty(),
            "the guest committed nothing"
        );
        out.write_public(layout::COMMITTED, &execution.committed_bytes)?;
        let found = PublicStatement::decode(&execution.committed_bytes)?;
        out.write_public(layout::STATEMENT_JSON, statement_text(&found, None)?)?;
        out.require_exactly(false)?;
        let matches = expected.map_or("no challenge statement".to_string(), |e| {
            (execution.committed_bytes == e.encode()).to_string()
        });
        println!(
            "executed: the guest committed a statement for `{}`; matches the challenge's: {matches}",
            found.target
        );
        return Ok(());
    }
    let expected = expected.context("no expected statement")?;

    let phase = if wrap.is_some() { "wrap" } else { "compress" };
    eprintln!(
        "keygen (whitelist mode), then proving to {phase}; guest output goes to {}",
        log.display()
    );
    let mut prover = builder.build().map_err(build_error)?;
    let vk_bundle = prover.vk_bundle()?;
    let chunks = |proof: &pico_prover::Proof| {
        if let Some(n) = proof.chunk_count() {
            eprintln!("proved: {n} chunk proof(s)");
        }
    };

    // Pico v3.3 takes stdin in both entry points. Select one before running the guest.
    let (fresh, committed) = if let Some(wrap) = wrap {
        let bundle = {
            let _quiet = safety::Redirect::to_file(&log)?;
            prover.prove_evm(stdin)
        }
        .map_err(|e| guest_failed(e, &log))?;
        drop(prover);
        chunks(bundle.proof());
        let committed = bundle.proof().committed();
        (Fresh::Wrapped(Box::new(bundle), wrap), committed)
    } else {
        let proof = {
            let _quiet = safety::Redirect::to_file(&log)?;
            prover.prove_to(stdin, Phase::Compress)
        }
        .map_err(|e| guest_failed(e, &log))?;
        chunks(&proof);
        let committed = proof.committed();
        (Fresh::Compress(proof.export_compress_v5()?.0), committed)
    };
    let vkey = release(
        &mut out,
        fresh,
        &vk_bundle,
        committed.as_bytes(),
        &expected,
        Proved::InOneRun,
    )?;
    println!("proved `{}`", a.theorem);
    println!("vkey: {vkey}");
    println!("public env root: {}", stmt::hex32(&env.root));
    println!(
        "hand to the verifier: {} (never {})",
        out.public.display(),
        out.private.display()
    );
    Ok(())
}

/// What stands before the refusal of `--elf`, which goes with one run only, when the precheck
/// has just said that this proof takes several parts.
fn several_parts(reason: &str) -> String {
    format!("this proof takes several parts ({reason}); --split never tries it in one run")
}

/// What `prove` says before it proves a split: what it will make, where the leaf proofs are
/// kept, and how to go on after a stop. `wrap`: the gnark wrap asked for, which `aggregate`
/// has to be asked for again.
fn proving_plan(parts: usize, dir: &Path, out: &Path, wrap: Option<wrap::System>) -> String {
    let (wrapped, again) = match wrap {
        Some(system) => (
            format!(", which gnark wraps ({})", system.name()),
            format!(" {} --keys <DIR>", system.flag()),
        ),
        None => Default::default(),
    };
    format!(
        "proving {parts} leaf proof(s), then the aggregator's over them{wrapped}. Each leaf's \
         proof is kept under {} (private, like the Lean proof: never share it). If this run \
         stops, `pico-lean prove-leaf {out}` goes on with the leaves not yet proved, and \
         `pico-lean aggregate {out}{again}` makes the proof from them",
        dir.display(),
        out = out.display()
    )
}

/// A fresh proof before it is released into `public/`: one run's and the aggregator's alike.
pub(crate) enum Fresh {
    /// A COMPRESS envelope.
    Compress(Vec<u8>),
    /// What a gnark wrap is made from, with the wrap that was asked for.
    Wrapped(Box<pico_prover::EvmBundle>, wrap::Plan),
}

/// Whose proof `release` is given.
#[derive(Clone, Copy)]
enum Proved {
    /// The guest's, of a proof made in one run.
    InOneRun,
    /// The aggregator's, of a proof made in several parts.
    InSeveralParts,
}

/// The last step of every proving run: the fresh proof is held to the expected statement,
/// wrapped by gnark where a wrap was asked for, checked as a verifier will check it, and written
/// with its statement into `public/`, which must then hold exactly these files. Returns the
/// program id a verifier pins.
///
/// One function for a proof made in one run and for the aggregator's proof: what is handed
/// over, and what is checked before it is, does not depend on how the proof was made.
fn release(
    out: &mut Layout,
    fresh: Fresh,
    vk_bundle: &[u8],
    committed: &[u8],
    expected: &PublicStatement,
    proved: Proved,
) -> Result<String> {
    let who = match proved {
        Proved::InOneRun => "guest",
        Proved::InSeveralParts => "aggregator",
    };
    ensure!(
        committed == expected.encode(),
        "the {who} committed a statement other than the challenge's; no public files written"
    );
    let vkey = vkey_of_bundle(vk_bundle)?;
    if let Proved::InSeveralParts = proved {
        // The id a verifier is told to pin is the embedded aggregator's.
        ensure!(
            vkey == vkey_of_elf(Program::Agg.embedded_elf()?)?,
            "the fresh proof names another program than the embedded aggregator; no public \
             files written"
        );
    }
    match fresh {
        Fresh::Wrapped(bundle, wrap) => {
            let proof_file = wrap.system().proof_file();
            // gnark's proof is checked there against the id and the committed bytes.
            let data = wrap.prove(*bundle, out, &vkey, committed)?;
            out.write_public(proof_file, data)?;
        }
        Fresh::Compress(envelope) => {
            pico_verifier::verify_compress(vk_bundle, &envelope, committed)
                .map_err(|e| anyhow::anyhow!("the fresh proof does not verify: {e}"))?;
            out.write_public(layout::PROOF, &envelope)?;
            out.write_public(layout::BUNDLE, vk_bundle)?;
        }
    }
    out.write_public(layout::COMMITTED, committed)?;
    out.write_public(
        layout::STATEMENT_JSON,
        statement_text(expected, Some(&vkey))?,
    )?;
    // Code that is not this tool's may have run on this machine since public/ was found empty,
    // such as the Challenge's when it was built: hand over only what this run wrote, as it
    // wrote it. The proof was verified above, in either branch.
    out.require_exactly(true)?;
    Ok(vkey)
}

/// A fresh proof made in several parts: released as one run's is, then the last lines of
/// `prove`.
fn finish_split(
    out: &mut Layout,
    proof: AggregatorProof,
    expected: &PublicStatement,
    parts: usize,
) -> Result<()> {
    // The aggregator commits the single run's statement under the split checker's identity.
    let expected = &expected.clone().with_split_checker();
    let vkey = release(
        out,
        proof.fresh,
        &proof.vk_bundle,
        &proof.committed,
        expected,
        Proved::InSeveralParts,
    )?;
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
    Ok(())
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
    pub threads: Option<std::num::NonZeroUsize>,
    pub emulation_workers: Option<std::num::NonZeroUsize>,
    pub chunk_size_log2: Option<u8>,
    pub faults: Vec<String>,
}

impl StoredArgs {
    /// The checked split stored under `<out>/private/split`, and how to prove.
    fn open(&self) -> Result<(Layout, PathBuf, split::Checked, How)> {
        setup(self.threads, self.gpu)?;
        let how = How::resolve(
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
        Ok((out, dir, checked, how))
    }
}

/// The chunk size a stored split was planned at, from its plan. `None` where the plan does not
/// say, or names a size this pico-lean does not prove at.
fn planned_chunk_log2(dir: &Path) -> Option<u8> {
    let plan = std::fs::read(dir.join(split::PLAN)).ok()?;
    let plan: serde_json::Value = serde_json::from_slice(&plan).ok()?;
    u8::try_from(plan["chunk_log2"].as_u64()?)
        .ok()
        .filter(|log2| (22..=23).contains(log2))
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
        &term,
    )?;
    let parts = checked.leaves.len();
    // Counted by looking at each: a file of that name is not yet a leaf's proof.
    let proved = splitprove::proved_leaves(&checked, &dir, &term)?;
    println!(
        "{proved} of {parts} leaf proof(s) are in {} (private){}",
        dir.display(),
        if proved == parts {
            format!(
                ": `pico-lean aggregate {}` makes the proof",
                a.out.display()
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
    let (root_faults, unchecked) = split_faults(&a.faults)?;
    // Before the stored split is read, which is the first thing that can refuse this run.
    start_on_public(&Layout::new(&a.out))?;
    let (mut out, dir, checked, how) = a.open()?;
    // The keys and the gnark backend, before anything is proved.
    let wrap = wrap
        .map(|options| options.prepare(&out.public))
        .transpose()?;
    how.announce(true);
    warn_of_plonk_memory(wrap.as_ref().map(wrap::Plan::system), how.mem_gib);
    let term = safety::Terminal::stderr()?;
    let settings = how.split(unchecked);
    let proof = splitprove::aggregate(&checked, &dir, &settings, &root_faults, &term, wrap)?;
    finish_split(&mut out, proof, &checked.statement, checked.leaves.len())
}

/// `aggregate` starts on `public/` as `prove` does, in a directory that holds a stored split.
/// The files an earlier run of this tool wrote there are removed, whichever they are: the dry
/// run's two, a proof of an earlier `aggregate` or of a `prove` that was stopped while it wrote.
/// So a refused run leaves no proof that looks like its own, and a finished one no mixture of
/// two runs' files. Anything else in `public/` refuses the run, since the whole directory is
/// handed to the verifier.
///
/// A directory without a stored split is not what `aggregate` is for, and is left as it is.
fn start_on_public(out: &Layout) -> Result<()> {
    if !out.private("split").join(split::PLAN).is_file() {
        return Ok(());
    }
    out.create()?;
    out.require_empty_public_or("move them out of it before `aggregate`")
}

/// Print what the precheck predicts the guest will cost, before the long run.
fn report_estimate(
    e: &precheck::Estimate,
    export_bytes: u64,
    heap: u64,
    chunk_log2: u8,
    proving: bool,
    wrap: Option<wrap::System>,
) {
    let cycles = predicted_cycles(e, export_bytes);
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

/// Threads that shape the records of one emulated leaf while its emulator goes on.
const EMULATION_ROW_COUNTERS: usize = 4;
/// Host memory one emulated leaf is allowed for, in GiB: its emulator and the records its
/// counters hold. Runs of 10 to 15 G cycles have peaked at 12 GiB.
const EMULATION_GIB: u64 = 16;

/// How many leaves are in the emulator at once: as many as leaf checks are in work at once,
/// within the host's memory. A leaf is emulated inside its check, and the split check has no
/// more than `split::MOST_LEAVES_AT_ONCE` of them in work whatever `--threads` says.
fn emulations_at_once(mem_gib: u64, jobs: usize) -> usize {
    let jobs = jobs.min(split::MOST_LEAVES_AT_ONCE);
    let by_memory = if mem_gib == 0 {
        1
    } else {
        (mem_gib / EMULATION_GIB) as usize
    };
    by_memory.clamp(1, jobs.max(1))
}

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
/// passes with checked theorems left as theorems, the statement crate's advice. Any other error
/// comes back as it is.
fn explain_refusal(e: anyhow::Error, r: &Refused<'_>, sealed: bool) -> anyhow::Error {
    let Some(rejected) = e.downcast_ref::<precheck::Rejected>() else {
        return e;
    };
    let mut text = e.to_string();
    let name = rejected
        .at
        .and_then(|index| crate::leaf::declaration_name(r.guest_export, index));
    if let Some(name) = name {
        let log = r.out.private("refused-declaration.log");
        let line = format!("the declaration whose check did not pass: {name}\n");
        if std::fs::write(&log, line).is_ok() {
            text += &format!(
                "\nThe declaration whose check did not pass is named in {} (private).",
                log.display()
            );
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
    anyhow::anyhow!(text)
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

/// What `--split` makes of the precheck's answer on one run: the reason the proof is made in
/// several parts, or the warning for a proof that may not fit one run and is not allowed
/// several.
fn split_decision(
    mode: SplitMode,
    too_large: Option<&'static str>,
) -> (Option<&'static str>, Option<String>) {
    match (mode, too_large) {
        (SplitMode::Auto, reason) => (reason, None),
        // Not refused: the estimate of the rows is a band, and only its high end is over.
        (SplitMode::Never, Some(reason)) => (
            None,
            Some(format!(
                "WARNING: {reason}, and --split never proves in one run or not at all: such a \
                 proof fails only at its end. Pass --split auto to prove it in several parts"
            )),
        ),
        _ => (None, None),
    }
}

/// The estimate of a check that has to fit one run because nothing can cut it: `--checker
/// both` has no leaf program. Refused when the check is over the guest's heap (`heap_limit`,
/// 0 for none), and when even the low end of the estimate of its global rows is over
/// `row_limit`; a run whose high end alone is over gets a warning, since the estimate is a
/// band.
///
/// The rows are estimated with the default guest's figures. The guest with both checkers does
/// more work on the same proof, so for it they are a lower bound.
fn one_run_or_nothing(
    outcome: precheck::Outcome,
    heap_limit: u64,
    export_bytes: u64,
    chunk_log2: u8,
    row_limit: u64,
) -> Result<precheck::Estimate> {
    let way_out = "`--checker both` proves in one run only: there is no leaf program for the \
                   second checker. Without `--checker both` the default checker proves it in \
                   several parts";
    let estimate = match outcome {
        precheck::Outcome::Passed(estimate) => estimate,
        precheck::Outcome::OutOfHeap => bail!("{}. {way_out}", precheck::OverHeap(heap_limit)),
    };
    let band = rows::NANODA_GUEST.estimate(
        predicted_cycles(&estimate, export_bytes),
        estimate.heap_peak,
        chunk_log2,
    );
    let figures = format!(
        "its global rows are estimated at {} to {} of the limit of one proof",
        rows::percent(band.low, row_limit),
        rows::percent(band.high, row_limit)
    );
    match band.outlook(row_limit) {
        rows::Outlook::Fits => {}
        rows::Outlook::Unsure => eprintln!(
            "WARNING: one run may not hold this proof: {figures}. Such a proof fails only at \
             its end. {way_out}"
        ),
        rows::Outlook::Over => {
            bail!("one run does not hold this proof: {figures}. {way_out}. Nothing was proved")
        }
    }
    Ok(estimate)
}

/// The line that states what `auto` chose, why, and the figures the choice rests on: the heap
/// of the check against the guest's, and the band of the estimate of the global rows against
/// the limit of one proof.
fn choice_line(
    outcome: &precheck::Outcome,
    heap: u64,
    export_bytes: u64,
    chunk_log2: u8,
    row_limit: u64,
    reason: Option<&str>,
) -> String {
    let figures = match outcome {
        precheck::Outcome::OutOfHeap => format!(
            "the check takes more than the {} MiB of the guest's heap",
            heap >> 20
        ),
        precheck::Outcome::Passed(e) => {
            let band = rows::NANODA_GUEST.estimate(
                predicted_cycles(e, export_bytes),
                e.heap_peak,
                chunk_log2,
            );
            format!(
                "guest heap {} of {} MiB; global rows estimated at {} to {} of the limit of one \
                 proof",
                e.heap_peak.div_ceil(1 << 20),
                heap >> 20,
                rows::percent(band.low, row_limit),
                rows::percent(band.high, row_limit)
            )
        }
    };
    match reason {
        None => format!("choice: one run ({figures})"),
        Some(reason) => format!("choice: several parts, because {reason} ({figures})"),
    }
}

/// Under `--split auto`: why the proof is checked in several parts, or `None` when one run of
/// the guest fits: the check stays within the guest's heap, and even the high end of the
/// estimate of its global rows is within the limit of one proof.
fn one_run_does_not_fit(
    outcome: &precheck::Outcome,
    export_bytes: u64,
    chunk_log2: u8,
    row_limit: u64,
) -> Option<&'static str> {
    match outcome {
        precheck::Outcome::OutOfHeap => Some("one run would not fit the guest's heap"),
        precheck::Outcome::Passed(e) => {
            let band = rows::NANODA_GUEST.estimate(
                predicted_cycles(e, export_bytes),
                e.heap_peak,
                chunk_log2,
            );
            (band.outlook(row_limit) != rows::Outlook::Fits)
                .then_some("the global rows of one run may not fit one proof")
        }
    }
}

/// The guest's cycles as the native check predicts them: loading the binary export, then what
/// the checks ask of the allocator, in bytes and in requests (`cutter::CostModel`: the
/// checker's work is mostly building terms and big numbers). A guide only: the heap limit and
/// the row limit are what gate proving.
fn predicted_cycles(e: &precheck::Estimate, export_bytes: u64) -> u64 {
    let (bytes, requests) = e.checks();
    crate::cutter::CostModel::default().cycles(export_bytes, bytes, requests)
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

/// Names an unloadable guest ELF as such; other errors pass through.
fn build_error(e: pico_prover::ProveError) -> anyhow::Error {
    match e {
        pico_prover::ProveError::InvalidElf(why) => {
            anyhow::anyhow!("the guest ELF could not be loaded: {why}")
        }
        e => e.into(),
    }
}

fn guest_failed(e: pico_prover::ProveError, log: &Path) -> anyhow::Error {
    if matches!(e, pico_prover::ProveError::InvalidElf(_)) {
        return build_error(e);
    }
    anyhow::anyhow!(
        "the guest rejected the input or proving failed: {e} (guest output in {}, private)",
        log.display()
    )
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
        let plan =
            |wrap| super::proving_plan(3, Path::new("out/private/split"), Path::new("out"), wrap);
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
        assert!(!plan.contains("cuda") && !plan.contains("GPU"), "{plan}");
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

    /// Where nothing can cut a proof, what does not fit one run is refused before any work: a
    /// check over the heap, and rows over the limit even at the low end of their estimate.
    #[test]
    fn a_run_that_cannot_be_cut_is_refused_when_it_does_not_fit() {
        use crate::precheck::{Estimate, Outcome};
        let run = |outcome, limit| super::one_run_or_nothing(outcome, 1 << 30, 0, 23, limit);
        let estimate = Estimate {
            heap_peak: 1 << 20,
            bytes: 1_000_000_000,
            ..Estimate::default()
        };
        // The band of this check, to place the limit below, inside and above it.
        let band =
            crate::rows::NANODA_GUEST.estimate(super::predicted_cycles(&estimate, 0), 1 << 20, 23);
        assert!(band.low < band.high);
        // Fits: the limit is the high end itself.
        run(Outcome::Passed(estimate), band.high).unwrap();
        // The high end alone is over: warned, not refused.
        run(Outcome::Passed(estimate), band.high - 1).unwrap();
        run(Outcome::Passed(estimate), band.low).unwrap();
        // Even the low end is over: refused, with the figures and the way that exists.
        let rows = run(Outcome::Passed(estimate), band.low - 1)
            .unwrap_err()
            .to_string();
        assert!(
            rows.starts_with("one run does not hold this proof"),
            "{rows}"
        );
        assert!(rows.contains("of the limit of one proof"), "{rows}");
        let heap = run(Outcome::OutOfHeap, band.high).unwrap_err().to_string();
        for refusal in [&rows, &heap] {
            assert!(!refusal.contains("--split auto"), "{refusal}");
            assert!(refusal.contains("no leaf program"), "{refusal}");
        }
    }

    /// The choice is stated in one line, with its reason and the figures it rests on.
    #[test]
    fn the_choice_is_stated_with_its_figures() {
        use crate::precheck::{Estimate, Outcome};
        let passed = Outcome::Passed(Estimate {
            heap_peak: 5 << 20,
            bytes: 1_000_000_000,
            ..Estimate::default()
        });
        let limit = crate::rows::LIMIT;
        let one = super::choice_line(&passed, 1909 << 20, 0, 23, limit, None);
        assert!(
            one.starts_with("choice: one run (guest heap 5 of 1909 MiB; "),
            "{one}"
        );
        assert!(
            one.contains("% to ") && one.ends_with("of the limit of one proof)"),
            "{one}"
        );
        let reason = "the global rows of one run may not fit one proof";
        let parts = super::choice_line(&passed, 1909 << 20, 0, 23, limit, Some(reason));
        assert!(
            parts.starts_with("choice: several parts, because the global rows"),
            "{parts}"
        );
        assert!(parts.contains("guest heap 5 of 1909 MiB"), "{parts}");
        let heap = "one run would not fit the guest's heap";
        let over = super::choice_line(&Outcome::OutOfHeap, 1909 << 20, 0, 23, limit, Some(heap));
        assert!(
            over.contains("more than the 1909 MiB of the guest's heap"),
            "{over}"
        );
    }

    /// What is said when the precheck decides for several parts: the way to one run, for an
    /// option that needs one.
    #[test]
    fn what_several_parts_mean_is_said_when_they_are_decided() {
        let refusal = super::several_parts("the global rows of one run may not fit one proof");
        assert!(refusal.starts_with("this proof takes several parts (the global rows"));
        assert!(
            refusal.ends_with("--split never tries it in one run"),
            "{refusal}"
        );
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
        // not exist.
        for groth16 in [false, true] {
            let e = refusal(args(None, groth16, false));
            assert!(!e.contains("several parts") && !e.contains("wrap"), "{e}");
        }
        assert!(!std::path::Path::new("nowhere").exists());
    }

    #[test]
    fn auto_splits_when_one_run_is_over_the_heap_or_may_be_over_the_row_limit() {
        use crate::precheck::{Estimate, Outcome};
        let fits = |bytes: u64, heap_peak: u64| {
            let estimate = Estimate {
                heap_peak,
                bytes,
                ..Estimate::default()
            };
            super::one_run_does_not_fit(&Outcome::Passed(estimate), 0, 23, crate::rows::LIMIT)
        };
        // 3.57 cycles a byte the checks request: 6 G cycles fit one proof, 9 G may not.
        assert_eq!(fits(6_000_000_000 * 100 / 357, 1 << 30), None);
        assert!(fits(9_000_000_000 * 100 / 357, 1 << 30)
            .unwrap()
            .contains("global rows"));
        let limit = crate::rows::LIMIT;
        assert!(
            super::one_run_does_not_fit(&Outcome::OutOfHeap, 0, 23, limit)
                .unwrap()
                .contains("heap")
        );
        // On both sides of the bound: one run while even the high end of the estimate is
        // within the limit, several parts from one unit over it.
        let estimate = Estimate {
            heap_peak: 1 << 20,
            bytes: 1_000_000_000,
            ..Estimate::default()
        };
        let band =
            crate::rows::NANODA_GUEST.estimate(super::predicted_cycles(&estimate, 0), 1 << 20, 23);
        let at = |limit| super::one_run_does_not_fit(&Outcome::Passed(estimate), 0, 23, limit);
        assert_eq!(at(band.high), None);
        assert!(at(band.high - 1).unwrap().contains("global rows"));
        assert!(at(band.low - 1).is_some());
    }

    /// `auto` splits a proof that one run may not hold; `never` proves it in one run and says
    /// what that risks; a proof that fits is neither split nor warned about.
    #[test]
    fn split_never_warns_where_auto_would_split() {
        use super::{split_decision, SplitMode};
        let reason = "the global rows of one run may not fit one proof";
        assert_eq!(
            split_decision(SplitMode::Auto, Some(reason)),
            (Some(reason), None)
        );
        let (split, warning) = split_decision(SplitMode::Never, Some(reason));
        assert_eq!(split, None);
        let warning = warning.expect("a warning");
        assert!(warning.starts_with("WARNING: "), "{warning}");
        assert!(
            warning.contains(reason) && warning.contains("--split never"),
            "{warning}"
        );
        for mode in [SplitMode::Auto, SplitMode::Never, SplitMode::Always] {
            assert_eq!(split_decision(mode, None), (None, None));
        }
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
        let e = super::finish_split(&mut out, proof, &statement("Foo.t"), 2).unwrap_err();
        assert!(
            e.to_string()
                .contains("a statement other than the challenge's"),
            "{e}"
        );
        assert_eq!(std::fs::read_dir(&out.public).unwrap().count(), 0);
    }

    #[test]
    fn leaves_are_emulated_as_memory_allows() {
        let at_once = super::emulations_at_once;
        // 16 GiB a leaf; never more than leaf checks at once, never none, one when the host's
        // memory is unknown.
        assert_eq!([at_once(15, 8), at_once(16, 8), at_once(47, 8)], [1, 1, 2]);
        // Nor more than the split check has in work at once, whatever was asked for.
        assert_eq!(at_once(1024, 64), crate::split::MOST_LEAVES_AT_ONCE);
        assert_eq!(
            [at_once(1024, 8), at_once(1024, 1), at_once(0, 8)],
            [8, 1, 1]
        );
    }

    /// `aggregate` starts on `public/` as `prove` does. A refused one leaves no file of an
    /// earlier run there: they go before the stored split is read, the proof of either wrap
    /// and the statement's two files with them, so that no later run can end with a mixture.
    /// What this tool did not write refuses the run, and is left where it is. A directory that
    /// holds no split is left as it is.
    #[test]
    fn a_refused_aggregate_leaves_no_file_of_an_earlier_run() {
        use crate::layout::{Layout, BUNDLE, COMMITTED, PROOF, PUBLIC_FILES};
        let tmp = tempfile::tempdir().unwrap();
        let args = |out: &std::path::Path| super::StoredArgs {
            out: out.into(),
            gpu: false,
            concurrency: None,
            threads: None,
            emulation_workers: None,
            chunk_size_log2: None,
            faults: vec![],
        };
        let earlier = |name: &str| {
            let out = Layout::new(&tmp.path().join(name));
            out.create().unwrap();
            for file in PUBLIC_FILES {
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
        // A stored split that cannot be read: refused, and the earlier run's files are gone,
        // with the staging a killed wrap left.
        let out = earlier("split");
        std::fs::create_dir_all(out.private("split")).unwrap();
        std::fs::write(out.private("split").join(crate::split::PLAN), b"{}").unwrap();
        let staging = out.private(&format!("{}killed", crate::layout::WRAP_STAGING));
        std::fs::create_dir(&staging).unwrap();
        super::aggregate_cmd(args(&tmp.path().join("split")), None).unwrap_err();
        assert_eq!(files(&out), Vec::<String>::new());
        assert!(!staging.exists());
        // A file this tool did not write: refused for it, before the stored split is read, and
        // the file is left.
        std::fs::write(out.public("notes.txt"), b"not a proof's").unwrap();
        let e = super::aggregate_cmd(args(&tmp.path().join("split")), None).unwrap_err();
        assert!(
            format!("{e:#}").contains(
                "holds files that are not a proof's (\"notes.txt\"): move them out of it before \
                 `aggregate`"
            ),
            "{e:#}"
        );
        assert_eq!(files(&out), ["notes.txt"]);
        // No stored split: refused, and nothing is touched.
        let out = earlier("unsplit");
        let e = super::aggregate_cmd(args(&tmp.path().join("unsplit")), None).unwrap_err();
        assert!(format!("{e:#}").contains("no checked split here"), "{e:#}");
        assert!(out.public(PROOF).exists() && out.public(BUNDLE).exists());
        assert!(out.public(COMMITTED).exists());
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
            threads: None,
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
        let how = |flag, planned| super::How::resolve(None, None, flag, planned).unwrap();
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

    #[test]
    fn estimate_matches_measured_guest_runs() {
        // What the precheck child reports (bytes and requests in all, and of them before type
        // checking started), the binary export's bytes, and the guest's cycles: the T1 test
        // fixture, a proof by `omega`, and a kernel evaluation.
        for (bytes, requests, load_bytes, load_requests, export, cycles) in [
            (
                7_242_557u64,
                67_512u64,
                5_458_145u64,
                57_284u64,
                59_799u64,
                92_197_583u64,
            ),
            (64_914_837, 436_222, 8_647_298, 72_328, 102_616, 823_596_546),
            (52_016_636, 164_382, 615_773, 7_345, 6_612, 385_407_794),
        ] {
            let e = crate::precheck::Estimate {
                heap_peak: 0,
                bytes,
                requests,
                load_bytes,
                load_requests,
            };
            let p = super::predicted_cycles(&e, export) as f64 / cycles as f64;
            assert!((0.92..1.08).contains(&p), "{bytes} bytes: {p}");
        }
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
            faults: vec![],
            concurrency: None,
            threads: None,
            emulation_workers: None,
            chunk_size_log2: None,
        };
        for split in [super::SplitMode::Auto, super::SplitMode::Always] {
            let e = format!("{:#}", super::run(args(Some(split))).unwrap_err());
            assert!(e.contains("holds the proof of 1 leaf(s)"), "{e}");
            assert!(e.contains("prove-leaf"), "{e}");
        }
        // `--split never` plans no split: it gets as far as the project that is not there.
        let e = format!(
            "{:#}",
            super::run(args(Some(super::SplitMode::Never))).unwrap_err()
        );
        assert!(!e.contains("holds the proof of"), "{e}");
        assert_eq!(
            std::fs::read(out.public(PROOF)).unwrap(),
            b"of the earlier run"
        );
        assert!(root.is_file());
    }
}
