//! `pico-lean prove`: Lean build and export, native precheck, then a whitelist-mode Pico
//! proof to COMPRESS or a wrap bundle for gnark.

use std::path::{Path, PathBuf};

use anyhow::{bail, ensure, Context, Result};
use pico_prover::{Phase, Prover, Stdin};

use crate::{
    aggtree::Unchecked,
    checker::Checker,
    groth16, heapsim,
    layout::{self, Layout},
    lean::{self, Toolchain},
    precheck, public, rows, safety, split,
    splitprove::{self, AggregatorProof, RootFaults},
    stmt::{self, GuestRequest, PublicStatement},
    vkey::{statement_json, vkey_of_bundle, vkey_of_elf, Program},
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
    pub groth16: Option<groth16::Options>,
    pub export: Option<PathBuf>,
    pub skip_precheck: bool,
    /// Seconds the native precheck may run before it is stopped.
    pub precheck_timeout: std::num::NonZeroU64,
    pub ignore_heap_estimate: bool,
    /// `None`: one run, or the chained segments of `--segment-chunks` when one run does not fit.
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
    /// Target chunk budget per COMPRESS proof segment (`0` disables automatic segmentation).
    pub segment_chunks: u64,
}

/// Default per-segment chunk budget (`450` chunks keeps every segment comfortably below Pico's
/// `2,076,672` Global LogUp real-row cap even in worst-case memory/syscall-heavy workloads).
pub const DEFAULT_SEGMENT_CHUNKS: u64 = 450;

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
    fn resolve(
        concurrency: Option<std::num::NonZeroUsize>,
        emulation_workers: Option<std::num::NonZeroUsize>,
        chunk_size_log2: Option<u8>,
    ) -> Result<Self> {
        let mem_gib = host_mem_gib();
        let chunk_log2 = chunk_size_log2.unwrap_or_else(|| default_chunk_log2(mem_gib));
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
            match chunk_size_log2 {
                Some(_) => String::new(),
                None if chunk_log2 < 23 => format!(" (for {mem_gib} GiB RAM)"),
                None => " (default)".to_string(),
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

/// The test-only changes to a split's proving that `--fault` asks for: none in a release build.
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

pub fn run(mut a: ProveArgs) -> Result<()> {
    setup(a.threads, a.gpu)?;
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

    let anchor = a.file.as_deref().unwrap_or(&a.challenge);
    let project = lean::find_project(anchor, a.project.as_deref())?;
    let tc = Toolchain::locate(&project)?;
    let out = Layout::new(&a.out);
    out.create()?;
    let wrap = a
        .groth16
        .take()
        .map(|opts| opts.prepare(&out.public))
        .transpose()?;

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
    let how = How::resolve(a.concurrency, a.emulation_workers, a.chunk_size_log2)?;
    let mem_gib = how.mem_gib;
    let chunk_log2 = how.chunk_log2;
    if a.split.is_some() {
        ensure!(
            a.checker == Checker::Nanoda,
            "--split is for the default checker: a proof made in several parts is checked by \
             nanoda alone, and `--checker both` has no leaf or aggregator"
        );
    }
    let can_auto_segment = a.split.is_none()
        && !a.skip_precheck
        && a.segment_chunks > 0
        && a.faults.is_empty()
        && a.checker == Checker::Nanoda;
    // What a refusal by the native check is explained from.
    let refused = Refused {
        guest_export: &guest_export,
        export_bin: &guest_bin_path,
        request_bin: &request_path,
        witness_bin: &witness_path,
        out: &out,
        limit: std::time::Duration::from_secs(a.precheck_timeout.get()),
    };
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
        let too_large = one_run_does_not_fit(&outcome, elements[2].len() as u64, chunk_log2);
        if let precheck::Outcome::Passed(estimate) = &outcome {
            report_estimate(
                estimate,
                elements[2].len() as u64,
                heap,
                chunk_log2,
                !a.execute_only,
                wrap.is_some(),
            );
        }
        match (mode, too_large) {
            (SplitMode::Auto, reason) => split_reason = reason,
            // Not refused: the estimate of the rows is a band, and only its high end is over.
            (SplitMode::Never, Some(reason)) => eprintln!(
                "WARNING: {reason}, and --split never proves in one run or not at all: such a \
                 proof fails only at its end. Pass --split auto to prove it in several parts"
            ),
            _ => {}
        }
    } else if !can_auto_segment {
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
        let estimate = precheck::run(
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
        .map_err(|e| explain_refusal(e, &refused, false))?
        .in_one_run(limit)?;
        report_estimate(
            &estimate,
            elements[2].len() as u64,
            heap,
            chunk_log2,
            !a.execute_only,
            wrap.is_some(),
        );
    } else {
        eprintln!("native precheck (nanoda, same checker as the guest)");
        let heap = heapsim::guest_heap_bytes(&elf)?;
        let expected_ref = expected.as_ref().context("no expected statement")?;
        let timeout = std::time::Duration::from_secs(a.precheck_timeout.get());
        // Profile with `heap_limit = 0` so developments larger than one guest's 1.86 GiB heap
        // profile cleanly on the host and slice into bounded segments instead of aborting early.
        let prof = precheck::run_bytes(
            precheck::Input {
                export: &guest_bin_path,
                request: &request_path,
                witness: &witness_path,
            },
            &expected_ref.encode(),
            0,
            a.checker,
            &out.private("precheck.log"),
            timeout,
            None,
        )?;
        let seg_cycles = segment_predicted_cycles(&prof.estimate, elements[2].len() as u64);
        let seg_est_chunks = seg_cycles.div_ceil(cycles_per_chunk(chunk_log2)).max(1);
        let over_heap = !a.ignore_heap_estimate && prof.estimate.heap_peak > heap;
        let needs_split = seg_est_chunks > a.segment_chunks || over_heap;

        if needs_split && prof.private_unit_bytes.len() >= 2 {
            ensure!(
                wrap.is_none(),
                "segmented proofs currently support COMPRESS mode only (estimated {seg_est_chunks} \
                 chunk(s) exceeds --segment-chunks {}); pass --segment-chunks 0 to attempt a single proof",
                a.segment_chunks
            );
            return run_segmented(
                &a,
                &out,
                &elf,
                heap,
                mem_gib,
                chunk_log2,
                &guest_export,
                &tree,
                &request,
                expected_ref,
                &prof,
                seg_est_chunks,
            );
        }
        if over_heap {
            bail!(
                "the guest would run out of heap: checking this proof natively takes more than the \
                 guest's {:.2} GiB under the guest's allocator. Nothing was proved; pass \
                 --ignore-heap-estimate to run the guest anyway",
                heap as f64 / (1u64 << 30) as f64
            );
        }
        report_estimate(
            &prof.estimate,
            elements[2].len() as u64,
            heap,
            chunk_log2,
            !a.execute_only,
            wrap.is_some(),
        );
    }
    if let Some(reason) = split_reason {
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
                eprintln!(
                    "each leaf's guest is run in the emulator, for its exact count of global \
                     rows: {at_once} at a time, {counters} row counter(s) each"
                );
                Some(crate::leaf::Emulated::new(
                    std::env::current_exe()?,
                    out.private("split"),
                    chunk_log2,
                    std::num::NonZeroUsize::new(counters).expect("at least one"),
                    std::num::NonZeroUsize::new(at_once).expect("at least one"),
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
            ensure!(
                a.elf.is_none(),
                "--elf names the single-run guest; a proof made in several parts uses the leaf \
                 and aggregator programs embedded in this pico-lean"
            );
            ensure!(
                wrap.is_none(),
                "--groth16 cannot wrap a proof made in several parts in this version. Nothing \
                 was proved"
            );
            let (root_faults, unchecked) = split_faults(&a.faults)?;
            let dir = out.private("split");
            how.announce(true);
            eprintln!(
                "proving {parts} leaf proof(s), then the aggregator's over them. Each leaf's \
                 proof is kept under {} (private, like the Lean proof: never share it). If \
                 this run stops, `pico-lean prove-leaf {out_dir}` goes on with the leaves not \
                 yet proved, and `pico-lean aggregate {out_dir}` makes the proof from them",
                dir.display(),
                out_dir = a.out.display()
            );
            let term = safety::Terminal::stderr()?;
            let settings = how.split(unchecked);
            splitprove::prove_leaves(&checked, &dir, &settings, None, &term)?;
            if cfg!(feature = "cuda") {
                // Not a success: `public/` is empty until the aggregator is proved.
                bail!(
                    "the {parts} leaf proof(s) are made, but this GPU build does not make the \
                     aggregator's proof, so `{}` holds no proof yet. Finish with `pico-lean \
                     aggregate {}` from a pico-lean built without `cuda`",
                    a.out.join("public").display(),
                    a.out.display()
                );
            }
            let proof = splitprove::aggregate(&checked, &dir, &settings, &root_faults, &term)?;
            return finish_split(&out, &proof, expected, parts);
        }
        // `--execute-only`: every leaf's guest has run in the emulator where the leaf guest is
        // built in. The aggregator's guest is run where the proofs are made.
        let committed = checked.statement.encode();
        std::fs::write(out.public(layout::COMMITTED), &committed)?;
        write_statement_json(&out, &checked.statement, None)?;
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
        std::fs::write(out.public(layout::COMMITTED), &execution.committed_bytes)?;
        let found = PublicStatement::decode(&execution.committed_bytes)?;
        write_statement_json(&out, &found, None)?;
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
    let vkey = vkey_of_bundle(&vk_bundle)?;
    let checked_output = |proof: &pico_prover::Proof| -> Result<pico_prover::CommittedValues> {
        if let Some(n) = proof.chunk_count() {
            eprintln!("proved: {n} chunk proof(s)");
        }
        let committed = proof.committed();
        ensure!(
            committed.as_bytes() == expected.encode(),
            "the guest committed a statement other than the challenge's; no public files written"
        );
        Ok(committed)
    };

    // Pico v3.3 takes stdin in both entry points. Select one before running the guest.
    let committed = if let Some(wrap) = wrap {
        let bundle = {
            let _quiet = safety::Redirect::to_file(&log)?;
            prover.prove_evm(stdin)
        }
        .map_err(|e| guest_failed(e, &log))?;
        drop(prover);
        let committed = checked_output(bundle.proof())?;
        let data = wrap.prove(bundle, &out, &vkey, committed.as_bytes())?;
        std::fs::write(out.public(layout::GROTH16_PROOF), data)?;
        committed
    } else {
        let proof = {
            let _quiet = safety::Redirect::to_file(&log)?;
            prover.prove_to(stdin, Phase::Compress)
        }
        .map_err(|e| guest_failed(e, &log))?;
        let committed = checked_output(&proof)?;
        let (envelope, _) = proof.export_compress_v5()?;
        pico_verifier::verify_compress(&vk_bundle, &envelope, committed.as_bytes())
            .map_err(|e| anyhow::anyhow!("the fresh proof does not verify: {e}"))?;
        std::fs::write(out.public(layout::PROOF), &envelope)?;
        std::fs::write(out.public(layout::BUNDLE), &vk_bundle)?;
        committed
    };
    std::fs::write(out.public(layout::COMMITTED), committed.as_bytes())?;
    write_statement_json(&out, &expected, Some(&vkey))?;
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

/// A fresh proof made in several parts: checked as a verifier will check it, then written to
/// `public/` with the last lines of `prove`.
fn finish_split(
    out: &Layout,
    proof: &AggregatorProof,
    expected: &PublicStatement,
    parts: usize,
) -> Result<()> {
    // The aggregator commits the single run's statement under the split checker's identity.
    let expected = &expected.clone().with_split_checker();
    ensure!(
        proof.committed == expected.encode(),
        "the aggregator committed a statement other than the challenge's; no public files \
         written"
    );
    pico_verifier::verify_compress(&proof.vk_bundle, &proof.envelope, &proof.committed)
        .map_err(|e| anyhow::anyhow!("the fresh proof does not verify: {e}"))?;
    // The id a verifier is told to pin is the embedded aggregator's.
    let vkey = vkey_of_bundle(&proof.vk_bundle)?;
    ensure!(
        vkey == vkey_of_elf(Program::Agg.embedded_elf()?)?,
        "the fresh proof names another program than the embedded aggregator; no public files \
         written"
    );
    std::fs::write(out.public(layout::PROOF), &proof.envelope)?;
    std::fs::write(out.public(layout::BUNDLE), &proof.vk_bundle)?;
    std::fs::write(out.public(layout::COMMITTED), &proof.committed)?;
    write_statement_json(out, expected, Some(&vkey))?;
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
        )?;
        let out = Layout::new(&self.out);
        let dir = out.private("split");
        let checked = split::load(&dir, how.chunk_log2)?;
        Ok((out, dir, checked, how))
    }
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
    let proved = checked
        .leaves
        .iter()
        .filter(|l| {
            crate::leaf::leaf_dir(&dir, &l.units)
                .join(splitprove::ROOT)
                .is_file()
        })
        .count();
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
pub fn aggregate_cmd(a: StoredArgs) -> Result<()> {
    splitprove::refuse_gpu_build()?;
    let (out, dir, checked, how) = a.open()?;
    let (root_faults, unchecked) = split_faults(&a.faults)?;
    // A proof of an earlier run must not look like this run's if this one is refused.
    for name in [layout::PROOF, layout::BUNDLE, layout::GROTH16_PROOF] {
        match std::fs::remove_file(out.public(name)) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.into()),
            _ => {}
        }
    }
    std::fs::create_dir_all(&out.public)
        .with_context(|| format!("cannot create `{}`", out.public.display()))?;
    how.announce(true);
    let term = safety::Terminal::stderr()?;
    let proof = splitprove::aggregate(&checked, &dir, &how.split(unchecked), &root_faults, &term)?;
    finish_split(&out, &proof, &checked.statement, checked.leaves.len())
}

/// Print what the precheck predicts the guest will cost, before the long run.
fn report_estimate(
    e: &precheck::Estimate,
    export_bytes: u64,
    heap: u64,
    chunk_log2: u8,
    proving: bool,
    groth16: bool,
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
        if groth16 {
            eprintln!(
                "estimate: plus about {} for the Groth16 wrap",
                minutes(GROTH16_WRAP_MS)
            );
        }
    }
}

/// Cycles per byte of the binary export the guest decodes, and a conservative cycles/alloc_byte
/// ratio for the compact 20B-Expr guest, when sizing chained proof segments (calibrated on
/// 321-chunk secp256k1 runs at 17.8 and 14,998-chunk 880-module runs at 21.5). A guide only:
/// the heap limit is what gates proving.
const CYCLES_PER_EXPORT_BYTE: f64 = 310.0;
const SEGMENT_CYCLES_PER_ALLOC_BYTE: f64 = 21.5;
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

/// Threads that shape the records of one emulated leaf while its emulator goes on.
const EMULATION_ROW_COUNTERS: usize = 4;
/// Host memory one emulated leaf is allowed for, in GiB: its emulator and the records its
/// counters hold. Runs of 10 to 15 G cycles have peaked at 12 GiB.
const EMULATION_GIB: u64 = 16;

/// How many leaves are in the emulator at once: as many as leaf checks, within the host's
/// memory.
fn emulations_at_once(mem_gib: u64, jobs: usize) -> usize {
    let by_memory = if mem_gib == 0 {
        1
    } else {
        (mem_gib / EMULATION_GIB) as usize
    };
    by_memory.clamp(1, jobs.max(1))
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

/// Under `--split auto`: why the proof is checked in several parts, or `None` when one run of
/// the guest fits: the check stays within the guest's heap, and even the high end of the
/// estimate of its global rows is within the limit of one proof.
fn one_run_does_not_fit(
    outcome: &precheck::Outcome,
    export_bytes: u64,
    chunk_log2: u8,
) -> Option<&'static str> {
    match outcome {
        precheck::Outcome::OutOfHeap => Some("one run would not fit the guest's heap"),
        precheck::Outcome::Passed(e) => {
            let band = rows::NANODA_GUEST.estimate(
                predicted_cycles(e, export_bytes),
                e.heap_peak,
                chunk_log2,
            );
            (band.outlook(rows::LIMIT) != rows::Outlook::Fits)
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

fn segment_predicted_cycles(e: &precheck::Estimate, export_bytes: u64) -> u64 {
    (e.bytes as f64 * SEGMENT_CYCLES_PER_ALLOC_BYTE + export_bytes as f64 * CYCLES_PER_EXPORT_BYTE)
        as u64
}

#[allow(clippy::too_many_arguments)]
fn run_segmented(
    a: &ProveArgs,
    out: &Layout,
    elf: &[u8],
    heap: u64,
    mem_gib: u64,
    chunk_log2: u8,
    guest_export: &[u8],
    tree: &stmt::PublicEnvTree,
    base_request: &GuestRequest,
    expected: &PublicStatement,
    prof: &precheck::ProfiledEstimate,
    seg_est_chunks: u64,
) -> Result<()> {
    use rayon::prelude::*;

    let k_min = (seg_est_chunks.div_ceil(a.segment_chunks.max(1)) as usize)
        .max(2)
        .min(prof.private_unit_bytes.len());
    let total_unit_bytes: u64 = prof.private_unit_bytes.iter().map(|&c| c.max(1)).sum();
    let cycle_budget = ((a
        .segment_chunks
        .saturating_mul(cycles_per_chunk(chunk_log2)) as f64)
        / SEGMENT_CYCLES_PER_ALLOC_BYTE) as u64;
    let alloc_budget = cycle_budget
        .min(total_unit_bytes.div_ceil(k_min as u64))
        .max(1);

    let mut chain_salt = [0u8; 32];
    getrandom::getrandom(&mut chain_salt).map_err(|e| anyhow::anyhow!("OS RNG: {e}"))?;

    let segments = stmt::pubenv::plan_segments(
        guest_export,
        tree,
        &prof.private_unit_bytes,
        alloc_budget,
        chain_salt,
        base_request,
    )
    .map_err(|e| {
        private_error(
            "cannot slice the private export into segments",
            e,
            &out.private("segment-plan.log"),
        )
    })?;
    let num_segs = segments.len();
    ensure!(
        (1..=crate::verify::MAX_SEGMENTS).contains(&num_segs),
        "segmented plan produced {num_segs} segment(s), outside 1..={}",
        crate::verify::MAX_SEGMENTS
    );

    let priv_segs_root = out.private(layout::SEGMENTS_DIR);
    std::fs::create_dir_all(&priv_segs_root)?;
    let timeout = std::time::Duration::from_secs(a.precheck_timeout.get());
    let seg_heap_limit = if a.ignore_heap_estimate { 0 } else { heap };

    let seg_estimates: Vec<precheck::Estimate> = segments
        .par_iter()
        .enumerate()
        .map(|(idx, seg)| -> Result<precheck::Estimate> {
            let dir = priv_segs_root.join(format!("{idx:04}"));
            std::fs::create_dir_all(&dir)?;
            let req_path = dir.join("request.bin");
            let exp_path = dir.join("guest-export.bin");
            let wit_path = dir.join("witness.bin");
            let log_path = dir.join("precheck.log");
            std::fs::write(&req_path, &seg.request_bytes)?;
            std::fs::write(&exp_path, &seg.export_bin)?;
            std::fs::write(&wit_path, &seg.witness_bytes)?;
            let res = precheck::run_bytes(
                precheck::Input {
                    export: &exp_path,
                    request: &req_path,
                    witness: &wit_path,
                },
                &seg.expected_statement.encode(),
                seg_heap_limit,
                Checker::Nanoda,
                &log_path,
                timeout,
                None,
            )
            .with_context(|| format!("segment {idx:04}"))?;
            Ok(res.estimate)
        })
        .collect::<Result<Vec<_>>>()?;

    let max_heap = seg_estimates
        .iter()
        .map(|e| e.heap_peak)
        .max()
        .unwrap_or(0);
    let total_cycles_est: u64 = seg_estimates
        .iter()
        .zip(&segments)
        .map(|(e, seg)| segment_predicted_cycles(e, seg.export_bin.len() as u64))
        .sum();
    let total_chunks_est: u64 = seg_estimates
        .iter()
        .zip(&segments)
        .map(|(e, seg)| {
            segment_predicted_cycles(e, seg.export_bin.len() as u64)
                .div_ceil(cycles_per_chunk(chunk_log2))
                .max(1)
        })
        .sum();
    let max_chunks_est: u64 = seg_estimates
        .iter()
        .zip(&segments)
        .map(|(e, seg)| {
            segment_predicted_cycles(e, seg.export_bin.len() as u64)
                .div_ceil(cycles_per_chunk(chunk_log2))
                .max(1)
        })
        .max()
        .unwrap_or(1);

    eprintln!(
        "segmented plan: {num_segs} segment(s); max segment guest heap {} of {} MiB; about {} cycles, \
         {total_chunks_est} total chunk(s) (max ~{max_chunks_est} chunk(s)/segment)",
        max_heap.div_ceil(1 << 20),
        heap >> 20,
        millions(total_cycles_est),
    );
    if !a.execute_only {
        eprintln!(
            "estimate: proving {num_segs} segment(s) takes roughly {} on one GPU",
            minutes(num_segs as u64 * GPU_SETUP_MS + total_chunks_est * GPU_MS_PER_CHUNK),
        );
    }

    let make_builder = || -> Result<pico_prover::ProverBuilder> {
        let mut builder = Prover::builder(elf)
            .shipped_whitelist()
            .chunk_size(1 << chunk_log2);
        let (concurrency, _) = match (a.concurrency, std::env::var("PROVE_CONCURRENCY")) {
            (Some(n), _) => (n, String::new()),
            (None, Ok(v)) => {
                let n: std::num::NonZeroUsize = v
                    .trim()
                    .parse()
                    .with_context(|| format!("PROVE_CONCURRENCY=`{v}` is not a positive integer"))?;
                (n, " (PROVE_CONCURRENCY)".to_string())
            }
            (None, Err(_)) => {
                let n = default_concurrency(mem_gib, chunk_log2);
                (std::num::NonZeroUsize::new(n).unwrap(), String::new())
            }
        };
        builder = builder.concurrency(concurrency);
        let workers = match a.emulation_workers {
            Some(n) => Some(n),
            None if mem_gib < 32 => std::num::NonZeroUsize::new(2),
            None => None,
        };
        if let Some(n) = workers {
            builder = builder.emulation_workers(n);
        }
        Ok(builder)
    };

    let pub_segs_root = out.public(layout::SEGMENTS_DIR);

    if a.execute_only {
        std::fs::create_dir_all(&pub_segs_root)?;
        let builder = make_builder()?;
        let mut total_cycles = 0u64;
        let mut total_chunks = 0u64;
        let mut max_seg_chunks = 0u64;
        let mut committed_vec = Vec::with_capacity(num_segs);

        for (idx, seg) in segments.iter().enumerate() {
            let mut seg_salt = [0u8; 32];
            getrandom::getrandom(&mut seg_salt).map_err(|e| anyhow::anyhow!("OS RNG: {e}"))?;
            let mut stdin = Stdin::new();
            stdin.write_bytes(&seg_salt);
            stdin.write_bytes(&seg.request_bytes);
            stdin.write_bytes(&seg.export_bin);
            stdin.write_bytes(&seg.witness_bytes);

            let log = priv_segs_root.join(format!("{idx:04}/prove.log"));
            eprintln!(
                "executing segment {}/{num_segs} (no proof); guest output goes to {}",
                idx + 1,
                log.display()
            );
            let execution = {
                let _quiet = safety::Redirect::to_file(&log)?;
                builder.execute_chunked(stdin)
            }
            .map_err(|e| guest_failed(e, &log))?;
            eprintln!(
                "executed segment {}/{num_segs}: {} cycle(s) in {} chunk(s)",
                idx + 1,
                execution.cycles,
                execution.chunks
            );
            ensure!(
                !execution.committed_bytes.is_empty(),
                "segment {idx:04} committed nothing"
            );
            let pub_seg_dir = pub_segs_root.join(format!("{idx:04}"));
            std::fs::create_dir_all(&pub_seg_dir)?;
            std::fs::write(pub_seg_dir.join(layout::COMMITTED), &execution.committed_bytes)?;
            total_cycles += execution.cycles;
            total_chunks += execution.chunks as u64;
            max_seg_chunks = max_seg_chunks.max(execution.chunks as u64);
            committed_vec.push(execution.committed_bytes);
        }

        let matches = crate::verify::judge_segment_chain(expected, &committed_vec).is_ok();
        write_segmented_statement_json(out, expected, None, num_segs)?;
        eprintln!(
            "executed: {total_cycles} cycle(s) in {total_chunks} chunk(s) across {num_segs} segment(s) \
             (max {max_seg_chunks} chunk(s)/segment)"
        );
        println!(
            "executed: the guest committed a statement for `{}`; matches the challenge's: {matches}",
            expected.target
        );
        return Ok(());
    }

    let builder = make_builder()?;
    eprintln!("keygen (whitelist mode), then proving {num_segs} segment(s) to compress");
    let mut prover = builder.build().map_err(build_error)?;
    let vk_bundle = prover.vk_bundle()?;
    let vkey = vkey_of_bundle(&vk_bundle)?;
    let mut committed_vec = Vec::with_capacity(num_segs);
    let mut staged_outputs: Vec<(Vec<u8>, Vec<u8>)> = Vec::with_capacity(num_segs);

    for (idx, seg) in segments.iter().enumerate() {
        let mut seg_salt = [0u8; 32];
        getrandom::getrandom(&mut seg_salt).map_err(|e| anyhow::anyhow!("OS RNG: {e}"))?;
        let mut stdin = Stdin::new();
        stdin.write_bytes(&seg_salt);
        stdin.write_bytes(&seg.request_bytes);
        stdin.write_bytes(&seg.export_bin);
        stdin.write_bytes(&seg.witness_bytes);

        let log = priv_segs_root.join(format!("{idx:04}/prove.log"));
        eprintln!(
            "proving segment {}/{num_segs}; guest output goes to {}",
            idx + 1,
            log.display()
        );
        let proof = {
            let _quiet = safety::Redirect::to_file(&log)?;
            prover.prove_to(stdin, Phase::Compress)
        }
        .map_err(|e| guest_failed(e, &log))?;
        if let Some(n) = proof.chunk_count() {
            eprintln!("proved segment {}/{num_segs}: {n} chunk proof(s)", idx + 1);
        }
        let committed = proof.committed();
        ensure!(
            committed.as_bytes() == seg.expected_statement.encode(),
            "segment {idx:04} committed unexpected bytes; no public files written"
        );
        let (envelope, _) = proof.export_compress_v5()?;
        pico_verifier::verify_compress(&vk_bundle, &envelope, committed.as_bytes())
            .map_err(|e| anyhow::anyhow!("fresh segment {idx:04} proof does not verify: {e}"))?;
        committed_vec.push(committed.as_bytes().to_vec());
        staged_outputs.push((envelope, committed.as_bytes().to_vec()));
    }

    crate::verify::judge_segment_chain(expected, &committed_vec)
        .map_err(|e| anyhow::anyhow!("fresh segment chain failed self-verification: {e}"))?;

    for (idx, (envelope, committed_bytes)) in staged_outputs.into_iter().enumerate() {
        let pub_seg_dir = pub_segs_root.join(format!("{idx:04}"));
        std::fs::create_dir_all(&pub_seg_dir)?;
        std::fs::write(pub_seg_dir.join(layout::PROOF), envelope)?;
        std::fs::write(pub_seg_dir.join(layout::COMMITTED), committed_bytes)?;
    }
    std::fs::write(out.public(layout::BUNDLE), &vk_bundle)?;
    write_segmented_statement_json(out, expected, Some(&vkey), num_segs)?;
    println!("proved `{}` ({num_segs} segments)", a.theorem);
    println!("vkey: {vkey}");
    println!(
        "public env root: {}",
        stmt::hex32(&base_request.public_env_root)
    );
    println!(
        "hand to the verifier: {} (never {})",
        out.public.display(),
        out.private.display()
    );
    Ok(())
}

fn write_segmented_statement_json(
    out: &Layout,
    s: &PublicStatement,
    vkey: Option<&str>,
    num_segments: usize,
) -> Result<()> {
    let mut v = statement_json(s, vkey);
    v["segments"] = serde_json::json!(num_segments);
    let text = serde_json::to_string_pretty(&v)?;
    std::fs::write(out.public(layout::STATEMENT_JSON), text + "\n")?;
    Ok(())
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

fn write_statement_json(out: &Layout, s: &PublicStatement, vkey: Option<&str>) -> Result<()> {
    let text = serde_json::to_string_pretty(&statement_json(s, vkey))?;
    std::fs::write(out.public(layout::STATEMENT_JSON), text + "\n")?;
    Ok(())
}

#[cfg(test)]
mod tests {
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

    #[test]
    fn auto_splits_when_one_run_is_over_the_heap_or_may_be_over_the_row_limit() {
        use crate::precheck::{Estimate, Outcome};
        let fits = |bytes: u64, heap_peak: u64| {
            let estimate = Estimate {
                heap_peak,
                bytes,
                ..Estimate::default()
            };
            super::one_run_does_not_fit(&Outcome::Passed(estimate), 0, 23)
        };
        // 3.57 cycles a byte the checks request: 6 G cycles fit one proof, 9 G may not.
        assert_eq!(fits(6_000_000_000 * 100 / 357, 1 << 30), None);
        assert!(fits(9_000_000_000 * 100 / 357, 1 << 30)
            .unwrap()
            .contains("global rows"));
        assert!(super::one_run_does_not_fit(&Outcome::OutOfHeap, 0, 23)
            .unwrap()
            .contains("heap"));
    }

    #[test]
    fn leaves_are_emulated_as_memory_allows() {
        let at_once = super::emulations_at_once;
        // 16 GiB a leaf; never more than leaf checks at once, never none, one when the host's
        // memory is unknown.
        assert_eq!([at_once(15, 8), at_once(16, 8), at_once(47, 8)], [1, 1, 2]);
        assert_eq!(
            [at_once(1024, 8), at_once(1024, 1), at_once(0, 8)],
            [8, 1, 1]
        );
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

    #[test]
    fn small_hosts_get_the_smaller_chunk() {
        let k = super::default_chunk_log2;
        let small = if cfg!(feature = "cuda") { 23 } else { 22 };
        assert_eq!(
            [k(0), k(24), k(94), k(95), k(920)],
            [23, small, small, 23, 23]
        );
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
}
