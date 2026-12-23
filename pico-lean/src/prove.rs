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
    precheck, public, safety,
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

pub fn run(a: ProveArgs) -> Result<()> {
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
    if a.skip_precheck {
        eprintln!("warning: --skip-precheck: going to the guest without the native check");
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
