//! `pico-lean prove`: Lean build and export, native precheck, then a whitelist-mode Pico
//! proof to COMPRESS or a wrap bundle for gnark.

use std::path::{Path, PathBuf};

use anyhow::{bail, ensure, Context, Result};
use pico_prover::{Phase, Prover, Stdin};

use crate::{
    checker::Checker,
    groth16, heapsim,
    layout::{self, Layout},
    lean::{self, Toolchain},
    precheck, public, safety, segments,
    stmt::{self, GuestRequest, PublicStatement},
    vkey::{statement_json, vkey_of_bundle},
};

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
    pub faults: Vec<String>,
    /// The verifier's 32-byte challenge; `None` commits zeros (replayable).
    pub verifier_challenge: Option<[u8; 32]>,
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

pub fn run(mut a: ProveArgs) -> Result<()> {
    safety::refuse_debug_env(std::env::vars_os())?;
    // Before anything touches rayon, or the global pool is already fixed.
    if let Some(n) = a.threads {
        rayon::ThreadPoolBuilder::new()
            .num_threads(n.get())
            .build_global()
            .context("--threads: setting up the thread pool")?;
    }
    check_gpu(a.gpu)?;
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
    let verifier_challenge = a.verifier_challenge.unwrap_or_else(|| {
        eprintln!(
            "WARNING: no --verifier-challenge: the proof commits a zero challenge and can be replayed \
             by anyone who holds it"
        );
        [0; 32]
    });
    let expected = challenge
        .map(|c| public::expected_statement(&c, &a.theorem, &env, verifier_challenge))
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
        verifier_challenge,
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
    let mem_gib = host_mem_gib();
    let chunk_log2 = a
        .chunk_size_log2
        .unwrap_or_else(|| default_chunk_log2(mem_gib));
    let can_auto_segment = !a.skip_precheck
        && a.segment_chunks > 0
        && a.faults.is_empty()
        && a.checker == Checker::Nanoda;
    if a.skip_precheck {
        eprintln!("warning: --skip-precheck: going to the guest without the native check");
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
        let estimate = precheck::run(
            precheck::Input {
                export: &guest_bin_path,
                request: &request_path,
                witness: &witness_path,
            },
            expected,
            if a.ignore_heap_estimate { 0 } else { heap },
            a.checker,
            &out.private("precheck.log"),
            std::time::Duration::from_secs(a.precheck_timeout.get()),
        )?;
        report_estimate(
            &estimate,
            elements[2].len() as u64,
            heap,
            chunk_log2,
            !a.execute_only,
            wrap.is_some(),
        );
    } else {
        let heap = heapsim::guest_heap_bytes(&elf)?;
        let expected_ref = expected.as_ref().context("no expected statement")?;
        let segmented = Segmented {
            a: &a,
            out: &out,
            elf: &elf,
            heap,
            mem_gib,
            chunk_log2,
            expected: expected_ref,
            request: &request,
            dir: out.private(if a.execute_only {
                layout::DRY_RUN_SEGMENTS_DIR
            } else {
                layout::SEGMENTS_DIR
            }),
        };
        // A segment's proof stays valid for these inputs, whichever run made it.
        let inputs = segments::inputs_digest(&[
            &elf,
            &elements[1],
            &elements[2],
            &elements[3],
            &expected_ref.encode(),
            &a.segment_chunks.to_le_bytes(),
            &[chunk_log2],
        ]);
        if !a.execute_only && wrap.is_none() {
            if let Some(plan) = unfinished_plan(&segmented, &inputs, &guest_export, &tree) {
                return run_segmented(&segmented, &plan);
            }
        }

        eprintln!("native precheck (nanoda, same checker as the guest)");
        let whole = precheck::Input {
            export: &guest_bin_path,
            request: &request_path,
            witness: &witness_path,
        };
        // A development larger than one guest's heap can still be cut into segments, so only a
        // single declaration is held to that heap here; each segment is checked against it later.
        let limits = precheck::HeapLimits {
            whole: 0,
            declaration: if a.ignore_heap_estimate { 0 } else { heap },
        };
        let log = out.private("precheck.log");
        let prof = precheck::run_bytes(
            whole,
            &expected_ref.encode(),
            limits,
            a.checker,
            &log,
            std::time::Duration::from_secs(a.precheck_timeout.get()),
        )?
        .passed(limits, &log)?;
        let seg_est_chunks = segment_chunks(&prof.estimate, elements[2].len() as u64, chunk_log2);
        let over_heap = !a.ignore_heap_estimate && prof.estimate.heap_peak > heap;
        let needs_split = seg_est_chunks > a.segment_chunks || over_heap;

        if needs_split && prof.private_unit_bytes.len() >= 2 {
            ensure!(
                wrap.is_none(),
                "segmented proofs currently support COMPRESS mode only (estimated {seg_est_chunks} \
                 chunk(s) exceeds --segment-chunks {}); pass --segment-chunks 0 to attempt a single proof",
                a.segment_chunks
            );
            if let Some(plan) = plan_segmented(
                &segmented,
                whole,
                &prof,
                seg_est_chunks,
                over_heap,
                &guest_export,
                &tree,
            )? {
                if !a.execute_only {
                    segments::save_plan(&segmented.dir, &inputs, &plan)?;
                }
                return run_segmented(&segmented, &plan);
            }
            eprintln!(
                "cutting this proof does not make it shorter; see {} (private)",
                segmented.dir.join("plan.log").display()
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
        if seg_est_chunks > a.segment_chunks {
            eprintln!(
                "WARNING: one proof for all of it may take more than the {} chunk(s) of \
                 --segment-chunks. Pico refuses a proof with too many chunks, and finds out only \
                 while proving",
                a.segment_chunks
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

    let mut stdin = Stdin::new();
    for e in &elements {
        stdin.write_bytes(e);
    }
    // Whitelist mode is mandatory: only its proofs verify outside this process. It also fixes the
    // stacked height, so concurrency and the chunk size are the memory knobs.
    let mut builder = Prover::builder(&elf)
        .shipped_whitelist()
        .chunk_size(1 << chunk_log2);
    let (concurrency, origin) = match (a.concurrency, std::env::var("PROVE_CONCURRENCY")) {
        (Some(n), _) => (n, String::new()),
        // The SDK always passes its own concurrency down, so the variable is applied here.
        (None, Ok(v)) => {
            let n: std::num::NonZeroUsize = v
                .trim()
                .parse()
                .with_context(|| format!("PROVE_CONCURRENCY=`{v}` is not a positive integer"))?;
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
    builder = builder.concurrency(concurrency);
    let workers = match a.emulation_workers {
        Some(n) => Some(n),
        None if mem_gib < 32 => std::num::NonZeroUsize::new(2),
        None => None,
    };
    if let Some(n) = workers {
        builder = builder.emulation_workers(n);
    }
    eprintln!(
        "settings: concurrency {concurrency}{origin}, chunk size 2^{chunk_log2}{}, threads {}, emulation workers {}",
        match a.chunk_size_log2 {
            Some(_) => String::new(),
            None if chunk_log2 < 23 => format!(" (for {mem_gib} GiB RAM)"),
            None => " (default)".to_string(),
        },
        rayon::current_num_threads(),
        workers.map_or("Pico default".to_string(), |n| n.to_string())
    );
    if !a.execute_only && !cfg!(feature = "cuda") {
        let peak = cpu_peak_gib(chunk_log2, concurrency.get());
        if mem_gib > 0 && mem_gib < peak {
            eprintln!(
                "WARNING: a proof with this many chunks can peak at about {peak} GiB, more than the \
                 {mem_gib} GiB of RAM here: expect heavy swapping. Lower --concurrency, use \
                 --chunk-size-log2 22, or prove on a larger host or a GPU"
            );
        }
    }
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

/// Guest cycles per byte the native check requests from the allocator, plus cycles per byte of
/// the binary export the guest decodes: the checker's work is mostly building terms and big
/// numbers, so the first tracks it, and decoding adds a cost per input byte (fitted on 16 guest
/// runs, within 8%; large literals can be underestimated by more). A guide only: the heap limit
/// is what gates proving.
const CYCLES_PER_ALLOC_BYTE: f64 = 10.3;
/// Conservative cycles/alloc_byte ratio for the compact 20B-Expr guest when sizing proof segments
/// (calibrated on 321-chunk secp256k1 runs at 17.8 and 14,998-chunk 880-module runs at 21.5).
const SEGMENT_CYCLES_PER_ALLOC_BYTE: f64 = 21.5;
const CYCLES_PER_EXPORT_BYTE: f64 = 310.0;
/// A chunk, as `executed: ... chunk(s)` counts them, ends after about this many cycles: 8M at
/// 2^23; 2^22 makes 1.7x as many chunks, not 2x (42 vs 25 on one 197M-cycle guest).
fn cycles_per_chunk(chunk_log2: u8) -> u64 {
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

fn predicted_cycles(e: &precheck::Estimate, export_bytes: u64) -> u64 {
    (e.bytes as f64 * CYCLES_PER_ALLOC_BYTE + export_bytes as f64 * CYCLES_PER_EXPORT_BYTE) as u64
}

fn segment_predicted_cycles(e: &precheck::Estimate, export_bytes: u64) -> u64 {
    (e.bytes as f64 * SEGMENT_CYCLES_PER_ALLOC_BYTE + export_bytes as f64 * CYCLES_PER_EXPORT_BYTE)
        as u64
}

/// The chunks a segment is sized by.
fn segment_chunks(e: &precheck::Estimate, export_bytes: u64, chunk_log2: u8) -> u64 {
    segment_predicted_cycles(e, export_bytes)
        .div_ceil(cycles_per_chunk(chunk_log2))
        .max(1)
}

/// A proof that is, or may be, made in segments.
struct Segmented<'a> {
    a: &'a ProveArgs,
    out: &'a Layout,
    elf: &'a [u8],
    heap: u64,
    mem_gib: u64,
    chunk_log2: u8,
    expected: &'a PublicStatement,
    request: &'a GuestRequest,
    /// The segments' private directory.
    dir: PathBuf,
}

/// The plan of a run with these inputs that did not finish, if there is one. Its segments passed
/// their checks then, and are cut the same way again.
fn unfinished_plan(
    s: &Segmented<'_>,
    inputs: &str,
    guest_export: &[u8],
    tree: &stmt::PublicEnvTree,
) -> Option<segments::Plan> {
    let (chain_salt, ranges, estimates) = segments::load_plan(&s.dir, inputs)?;
    // A plan this version cannot cut is no use: the run then starts over.
    let segments = stmt::pubenv::slice_pruned_export_by_ranges(
        guest_export,
        tree,
        &ranges,
        chain_salt,
        s.request,
    )
    .ok()?;
    eprintln!(
        "going on with an unfinished run of this proof: {} of {} segment(s) are proved, in {}",
        segments::proved(&s.dir, segments.len()),
        segments.len(),
        s.dir.display()
    );
    Some(segments::Plan {
        chain_salt,
        ranges,
        segments,
        estimates,
    })
}

/// Cut the proof into segments, each of which passes its own native check. `None` if it is better
/// left whole.
fn plan_segmented(
    s: &Segmented<'_>,
    whole: precheck::Input<'_>,
    prof: &precheck::ProfiledEstimate,
    seg_est_chunks: u64,
    over_heap: bool,
    guest_export: &[u8],
    tree: &stmt::PublicEnvTree,
) -> Result<Option<segments::Plan>> {
    let (a, chunk_log2) = (s.a, s.chunk_log2);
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

    let stale = segments::proved(&s.dir, crate::verify::MAX_SEGMENTS);
    if stale > 0 {
        eprintln!(
            "dropping {stale} proved segment(s) of an unfinished run with other inputs from {}",
            s.dir.display()
        );
    }
    segments::clear_dir(&s.dir)?;
    let parsed = segments::parse(guest_export, tree, s.request, &s.dir)?;
    eprintln!("cutting the proof into segments, and checking each natively");
    segments::Planner {
        parsed: &parsed,
        whole,
        unit_bytes: &prof.private_unit_bytes,
        budget: a.segment_chunks,
        whole_chunks: (!over_heap).then_some(seg_est_chunks),
        chunks: &|e, export_bytes| segment_chunks(e, export_bytes, chunk_log2),
        heap: if a.ignore_heap_estimate { 0 } else { s.heap },
        timeout: std::time::Duration::from_secs(a.precheck_timeout.get()),
        dir: &s.dir,
    }
    .plan(alloc_budget, chain_salt)
}

/// Execute or prove the segments of `plan`.
fn run_segmented(s: &Segmented<'_>, plan: &segments::Plan) -> Result<()> {
    let &Segmented {
        a,
        out,
        elf,
        heap,
        mem_gib,
        chunk_log2,
        expected,
        request: base_request,
        dir: ref priv_segs_root,
    } = s;
    let segments = &plan.segments;
    let num_segs = segments.len();
    let max_heap = plan
        .estimates
        .iter()
        .map(|e| e.heap_peak)
        .max()
        .unwrap_or(0);
    let export_bytes = |i: usize| segments[i].export_bin.len() as u64;
    let total_cycles_est: u64 = (0..num_segs)
        .map(|i| segment_predicted_cycles(&plan.estimates[i], export_bytes(i)))
        .sum();
    let chunks_est: Vec<u64> = (0..num_segs)
        .map(|i| segment_chunks(&plan.estimates[i], export_bytes(i), chunk_log2))
        .collect();
    let total_chunks_est: u64 = chunks_est.iter().sum();
    let max_chunks_est = chunks_est.iter().max().copied().unwrap_or(1);

    eprintln!(
        "segmented plan: {num_segs} segment(s); max segment guest heap {} of {} MiB; about {} cycles, \
         {total_chunks_est} total chunk(s) (max ~{max_chunks_est} chunk(s)/segment)",
        max_heap.div_ceil(1 << 20),
        heap >> 20,
        millions(total_cycles_est),
    );
    let over_budget = |i: usize| chunks_est[i] > a.segment_chunks;
    let over: Vec<String> = (0..num_segs)
        .filter(|&i| over_budget(i))
        .map(|i| format!("{} (about {})", i + 1, chunks_est[i]))
        .collect();
    if !over.is_empty() {
        eprintln!(
            "WARNING: {} segment(s) stay over --segment-chunks {}, because they cannot be cut or \
             mostly repeat what they share with the others: {}. Pico refuses a segment with too many \
             chunks, and finds out only while proving, so these are proved first",
            over.len(),
            a.segment_chunks,
            over.join(", ")
        );
    }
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
    let committed_vec: Vec<Vec<u8>> = segments
        .iter()
        .map(|seg| seg.expected_statement.encode())
        .collect();
    crate::verify::judge_segment_chain(expected, &committed_vec)
        .map_err(|e| anyhow::anyhow!("the planned segment chain does not verify: {e}"))?;

    // Segments are proved on their own, so those that may fail go first. Each proof is kept in
    // private/ as soon as it is made: a run that stops here goes on from there.
    let proof_path = |idx: usize| segments::segment_dir(priv_segs_root, idx).join(layout::PROOF);
    let mut order: Vec<usize> = (0..num_segs).collect();
    order.sort_by_key(|&idx| !over_budget(idx));
    for idx in order {
        let (seg, committed) = (&segments[idx], &committed_vec[idx]);
        // An earlier run's proof is used only if it verifies.
        let kept = std::fs::read(proof_path(idx)).is_ok_and(|envelope| {
            pico_verifier::verify_compress(&vk_bundle, &envelope, committed).is_ok()
        });
        if kept {
            eprintln!("segment {}/{num_segs} is already proved", idx + 1);
            continue;
        }
        let log = priv_segs_root.join(format!("{idx:04}/prove.log"));
        eprintln!(
            "proving segment {}/{num_segs}; guest output goes to {}",
            idx + 1,
            log.display()
        );
        let (envelope, chunks) = prove_segment(&mut prover, &vk_bundle, seg, committed, &log)
            .with_context(|| {
                format!(
                    "segment {}/{num_segs} (the {} proved so far are kept in {}, and the same \
                     command goes on from there)",
                    idx + 1,
                    segments::proved(priv_segs_root, num_segs),
                    priv_segs_root.display()
                )
            })?;
        segments::write_whole(&proof_path(idx), &envelope)?;
        eprintln!("proved segment {}/{num_segs}{chunks}", idx + 1);
    }

    for (idx, committed) in committed_vec.iter().enumerate() {
        let pub_seg_dir = segments::segment_dir(&pub_segs_root, idx);
        std::fs::create_dir_all(&pub_seg_dir)?;
        std::fs::copy(proof_path(idx), pub_seg_dir.join(layout::PROOF))?;
        std::fs::write(pub_seg_dir.join(layout::COMMITTED), committed)?;
    }
    std::fs::write(out.public(layout::BUNDLE), &vk_bundle)?;
    write_segmented_statement_json(out, expected, Some(&vkey), num_segs)?;
    segments::forget_plan(priv_segs_root)?;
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

/// One segment's COMPRESS proof, checked as a verifier will check it, and `: N chunk proof(s)` when
/// the prover counts them.
fn prove_segment(
    prover: &mut Prover,
    vk_bundle: &[u8],
    seg: &stmt::pubenv::PreparedSegment,
    committed: &[u8],
    log: &Path,
) -> Result<(Vec<u8>, String)> {
    let mut seg_salt = [0u8; 32];
    getrandom::getrandom(&mut seg_salt).map_err(|e| anyhow::anyhow!("OS RNG: {e}"))?;
    let mut stdin = Stdin::new();
    stdin.write_bytes(&seg_salt);
    stdin.write_bytes(&seg.request_bytes);
    stdin.write_bytes(&seg.export_bin);
    stdin.write_bytes(&seg.witness_bytes);
    let proof = {
        let _quiet = safety::Redirect::to_file(log)?;
        prover.prove_to(stdin, Phase::Compress)
    }
    .map_err(|e| guest_failed(e, log))?;
    ensure!(
        proof.committed().as_bytes() == committed,
        "the guest committed unexpected bytes"
    );
    let (envelope, _) = proof.export_compress_v5()?;
    pico_verifier::verify_compress(vk_bundle, &envelope, committed)
        .map_err(|e| anyhow::anyhow!("the fresh proof does not verify: {e}"))?;
    let chunks = proof
        .chunk_count()
        .map_or(String::new(), |n| format!(": {n} chunk proof(s)"));
    Ok((envelope, chunks))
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

fn millions(n: u64) -> String {
    if n >= 1_000_000_000 {
        format!("{:.1}G", n as f64 / 1e9)
    } else {
        format!("{:.1}M", n as f64 / 1e6)
    }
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
pub fn private_error(what: &str, e: impl std::fmt::Display, log: &Path) -> anyhow::Error {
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
        // (bytes the native check requested, binary export bytes, guest cycles): the T1 test
        // fixture, a kernel-evaluated secp256k1 scalar multiplication (no longer an example), the
        // nonce-reuse cost example.
        for (bytes, export, cycles) in [
            (7_242_067u64, 59_799u64, 92_580_391u64),
            (233_705_192, 162_692, 2_643_951_474),
            (35_023_740, 375_869, 513_561_235),
        ] {
            let e = crate::precheck::Estimate {
                heap_peak: 0,
                bytes,
            };
            let p = super::predicted_cycles(&e, export) as f64 / cycles as f64;
            assert!((0.9..1.1).contains(&p), "{bytes} bytes: {p}");
        }
        assert_eq!(super::millions(2_442_315), "2.4M");
        assert_eq!(super::millions(196_797_808), "196.8M");
        assert_eq!(super::millions(2_807_482_894), "2.8G");
        assert_eq!(super::minutes(1), "1 min");
    }
}
