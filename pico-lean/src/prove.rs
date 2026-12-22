//! `pico-lean prove`: Lean build and export, native precheck, then a whitelist-mode Pico
//! proof to COMPRESS or a wrap bundle for gnark.

use std::path::{Path, PathBuf};

use anyhow::{bail, ensure, Context, Result};
use pico_prover::{Phase, Prover, Stdin};

use crate::{
    groth16,
    layout::{self, Layout},
    lean::{self, Toolchain},
    precheck, public, safety,
    stmt::{self, GuestRequest, PublicStatement},
};

pub struct ProveArgs {
    pub file: Option<PathBuf>,
    pub theorem: String,
    pub challenge: PathBuf,
    pub project: Option<PathBuf>,
    pub out: PathBuf,
    pub gpu: bool,
    pub elf: Option<PathBuf>,
    pub env_args: public::EnvArgs,
    pub execute_only: bool,
    pub groth16: Option<groth16::Options>,
    pub export: Option<PathBuf>,
    pub skip_precheck: bool,
    /// Seconds the native precheck may run before it is stopped.
    pub precheck_timeout: std::num::NonZeroU64,
    pub faults: Vec<String>,
    /// The verifier's 32-byte challenge; `None` commits zeros (replayable).
    pub verifier_challenge: Option<[u8; 32]>,
    /// Chunk/recursion proofs in flight at once (memory knob); `None` = Pico's default.
    pub concurrency: Option<std::num::NonZeroUsize>,
    /// Prover threads (global rayon pool); `None` = RAYON_NUM_THREADS or all cores.
    pub threads: Option<std::num::NonZeroUsize>,
    /// Emulation replay workers; `None` = 2 below 32 GB, else Pico's default.
    pub emulation_workers: Option<std::num::NonZeroUsize>,
}

/// Host memory in GB as Pico reads it (total, or the cgroup limit); 0 when unreadable.
fn host_mem_gb() -> u64 {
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

/// Default chunk concurrency for `mem_gb`: all chunk records stay resident during the RISC-V
/// phase, so each extra chunk in flight costs tens of GB.
fn default_concurrency(mem_gb: u64) -> usize {
    (mem_gb.saturating_sub(30) / 35).clamp(1, 4) as usize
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
    let export = std::fs::read(&export_path)?;

    let challenge = public::export_challenge(
        &project,
        &tc,
        &a.challenge,
        &a.theorem,
        &out.private("challenge.ndjson"),
        &out.private("lake-challenge.log"),
    )?;
    let env = public::public_env(&project, &tc, &a.challenge, &a.env_args)?;
    let verifier_challenge = a.verifier_challenge.unwrap_or_else(|| {
        eprintln!(
            "WARNING: no --verifier-challenge: the proof commits a zero challenge and can be replayed \
             by anyone who holds it"
        );
        [0; 32]
    });
    let expected = public::expected_statement(&challenge, &a.theorem, &env, verifier_challenge)?;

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
    let elements = stmt::guest_input_elements(&salt, &request, &guest_export, &witness);
    let (request_path, witness_path) = (out.private("request.bin"), out.private("witness.bin"));
    std::fs::write(&request_path, &elements[1])?;
    std::fs::write(&witness_path, &elements[3])?;

    if a.skip_precheck {
        eprintln!("warning: --skip-precheck: going to the guest without the native check");
    } else {
        eprintln!("native precheck (nanoda, same checker as the guest)");
        precheck::run(
            &guest_export_path,
            &request_path,
            &witness_path,
            &expected,
            &out.private("precheck.log"),
            std::time::Duration::from_secs(a.precheck_timeout.get()),
        )?;
    }

    let mut stdin = Stdin::new();
    for e in &elements {
        stdin.write_bytes(e);
    }
    let elf = load_elf(a.elf.as_deref())?;
    // Whitelist mode is mandatory: only its proofs verify outside this process. It also fixes the
    // stacked height, so concurrency and threads are the only memory knobs.
    let mut builder = Prover::builder(&elf).shipped_whitelist();
    let mem_gb = host_mem_gb();
    let concurrency = match (a.concurrency, std::env::var("PROVE_CONCURRENCY")) {
        (Some(n), _) => {
            builder = builder.concurrency(n);
            n.to_string()
        }
        (None, Ok(v)) => format!("{v} (PROVE_CONCURRENCY)"),
        (None, Err(_)) => {
            let n = default_concurrency(mem_gb);
            builder = builder.concurrency(std::num::NonZeroUsize::new(n).unwrap());
            format!("{n} (for {mem_gb} GB RAM)")
        }
    };
    let workers = match a.emulation_workers {
        Some(n) => Some(n),
        None if mem_gb < 32 => std::num::NonZeroUsize::new(2),
        None => None,
    };
    if let Some(n) = workers {
        builder = builder.emulation_workers(n);
    }
    eprintln!(
        "settings: concurrency {concurrency}, threads {}, emulation workers {}",
        rayon::current_num_threads(),
        workers.map_or("Pico default".to_string(), |n| n.to_string())
    );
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
        let matches = execution.committed_bytes == expected.encode();
        println!(
            "executed: the guest committed a statement for `{}`; matches the challenge's: {matches}",
            found.target
        );
        return Ok(());
    }

    let phase = if wrap.is_some() { "wrap" } else { "compress" };
    eprintln!(
        "keygen (whitelist mode), then proving to {phase}; guest output goes to {}",
        log.display()
    );
    let mut prover = builder.build()?;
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

fn guest_failed(e: pico_prover::ProveError, log: &Path) -> anyhow::Error {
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

/// The guest program: `--elf`, else the ELF embedded at build time.
pub fn load_elf(elf: Option<&Path>) -> Result<Vec<u8>> {
    if let Some(p) = elf {
        return std::fs::read(p).with_context(|| format!("`{}`", p.display()));
    }
    #[cfg(pico_lean_embedded_elf)]
    return Ok(include_bytes!(env!("PICO_LEAN_GUEST_ELF")).to_vec());
    #[allow(unreachable_code)]
    {
        bail!("this pico-lean was built without the guest ELF (guest/elf/pico-lean-guest.elf); pass --elf")
    }
}

/// The guest identity a verifier pins: the bundle's `vm_vk` digest.
pub fn vkey_of_bundle(bundle: &[u8]) -> Result<String> {
    let b = pico_verifier::bundle::decode_vk_bundle_v3(bundle)
        .map_err(|e| anyhow::anyhow!("VK bundle: {e}"))?;
    Ok(b.vm_vk.digest_hex())
}

/// `pico-lean vkey`: the identity a whitelist-mode bundle names for `elf`, in the same spelling as
/// [`vkey_of_bundle`] (the 8-word `vm_vk` digest), without proving keygen.
pub fn vkey_of_elf(elf: &[u8]) -> Result<String> {
    let vm_vk =
        pico_vm::mle::machine::vk_bundle::riscv_vm_vk_for_elf(elf).map_err(anyhow::Error::msg)?;
    Ok(vm_vk.vm_vk().digest_hex())
}

/// The same id in the wrap circuit's / on-chain `vkey_hash` spelling (`ProgramId::vkey_hash`):
/// the 8 words packed base 2^31, first word most significant, as 32 big-endian bytes.
pub fn vkey_hash_bn254(vkey: &str) -> Result<String> {
    use pico_verifier::hash::{digest_from_u32s, digest_to_u32s};

    let h = crate::verify::normalize_vkey(vkey)?;
    let bytes = hex::decode(&h[2..])?;
    let words =
        std::array::from_fn(|i| u32::from_be_bytes(bytes[i * 4..i * 4 + 4].try_into().unwrap()));
    // The verifier supplies a raw digest. Reject any limb the field would reduce before
    // packing it in the same order as Pico's ProgramId::vkey_hash.
    ensure!(
        digest_to_u32s(&digest_from_u32s(&words)) == words,
        "--vkey must contain eight canonical KoalaBear words"
    );
    let mut limbs = [0u64; 4];
    for word in words {
        let mut carry = u128::from(word);
        for limb in &mut limbs {
            let wide = (u128::from(*limb) << 31) + carry;
            *limb = wide as u64;
            carry = wide >> 64;
        }
    }
    let out: Vec<u8> = limbs.iter().rev().flat_map(|l| l.to_be_bytes()).collect();
    Ok(format!("0x{}", hex::encode(out)))
}

pub fn statement_json(s: &PublicStatement, vkey: Option<&str>) -> serde_json::Value {
    let mut v = serde_json::json!({
        "format_version": s.format_version,
        "checker_id": stmt::hex32(&s.checker_id),
        "lean_export_format": s.lean_export_format,
        "target": s.target,
        "statement_digest": stmt::hex32(&s.statement_digest),
        "public_env_root": stmt::hex32(&s.public_env_root),
        "axiom_whitelist_digest": stmt::hex32(&s.axiom_whitelist_digest),
        "verifier_challenge": stmt::hex32(&s.verifier_challenge),
        "committed_hex": hex::encode(s.encode()),
    });
    if let Some(k) = vkey {
        v["vkey"] = k.into();
        if let Ok(b) = vkey_hash_bn254(k) {
            v["vkey_hash_bn254"] = b.into();
        }
    }
    v
}

fn write_statement_json(out: &Layout, s: &PublicStatement, vkey: Option<&str>) -> Result<()> {
    let text = serde_json::to_string_pretty(&statement_json(s, vkey))?;
    std::fs::write(out.public(layout::STATEMENT_JSON), text + "\n")?;
    Ok(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn default_concurrency_by_memory() {
        let c = super::default_concurrency;
        assert_eq!(
            [c(0), c(24), c(64), c(100), c(128), c(170), c(920)],
            [1, 1, 1, 2, 2, 4, 4]
        );
    }

    #[test]
    fn vkey_hash_requires_canonical_koalabear_words() {
        assert!(super::vkey_hash_bn254(&"7f000000".repeat(8)).is_ok());
        for i in 0..8 {
            let mut words = ["00000000"; 8];
            words[i] = "7f000001"; // KoalaBear modulus, still fits in 31 bits.
            assert!(super::vkey_hash_bn254(&words.concat()).is_err());
        }
        assert!(super::vkey_hash_bn254(&"ff".repeat(32)).is_err());
    }

    #[test]
    fn vkey_hash_packs_base_2_31_first_word_high() {
        // Words [1, 0, ..., 0] pack to 2^(31*7) = 2^217: byte 4 (big-endian) holds 2.
        let v = format!("0x00000001{}", "0".repeat(56));
        let mut want = [0u8; 32];
        want[4] = 2;
        assert_eq!(
            super::vkey_hash_bn254(&v).unwrap(),
            format!("0x{}", hex::encode(want))
        );
        // [.., 0, 1]: the last word is the least significant.
        let v = format!("0x{}00000001", "0".repeat(56));
        let mut want = [0u8; 32];
        want[31] = 1;
        assert_eq!(
            super::vkey_hash_bn254(&v).unwrap(),
            format!("0x{}", hex::encode(want))
        );
    }
}
