//! The proof of a guest that claims other proofs, built from the machines of `pico-vm`.
//!
//! The pinned Pico SDK proves a guest, and its `Prover` has no entry point that takes the proofs
//! a guest claims with `verify_pico_proof`. Until it has one, [`prove`] does what
//! `pico_prover::Prover::prove_to(stdin, Phase::Compress)` does for such a guest, with one
//! deferred node per claimed proof ahead of the guest's own leaves: emulate, prove the chunks,
//! the global LogUp's nodes, the deferred nodes, the convert leaves carrying the end of the
//! nodes' chain, the combine tree, compress, the v5 envelope.
//!
//! `SDK:` marks a setting or a check the SDK makes on its own path and keeps private, written
//! again here. This file goes when the SDK takes sub-proofs; `splitprove::prove_aggregator` is
//! its one caller.
//!
//! `SDK-ENTRY-POINT:` marks, across this crate, what else waits for that entry point: search
//! for it when the pinned Pico has one. Until then no unit test runs the tree made here, only
//! `tests/run_split_prove.sh`, with real proofs: run it whenever the pinned revision changes.

use std::{
    borrow::Borrow,
    num::NonZeroUsize,
    panic::{catch_unwind, AssertUnwindSafe},
    sync::Arc,
};

use anyhow::{anyhow, bail, ensure, Result};
use pico_mle_core::{
    p3_field::{PrimeCharacteristicRing, PrimeField32},
    StarkEngine,
};
use pico_verifier::{
    envelope::{encode_compress_v5, MleCompressProofV5},
    public_values::{committed_value_digest, committed_values_bound, recursion_public_values},
};
use pico_vm::{
    compiler::{
        riscv::compiler::{Compiler, SourceType},
        word::Word,
    },
    configs::stark_config::KoalaBearPoseidon2,
    emulator::{
        opts::{EmulatorOpts, ReplayWorkers, SnapshotMainMode},
        recursion::public_values::RECURSION_PUBLIC_VALUES_COL_MAP,
        riscv::{public_values::PublicValues, record::EmulationRecord},
        stdin::EmulatorStdin,
    },
    mle::{
        compress_params_with_128_bits_security,
        machine::{
            combine::CombineMachine,
            compress::CompressMachine,
            convert::{ConvertMachine, ProofWithVk},
            deferred::DeferredMachine,
            exe::RiscvVmVk,
            global_logup_nodes::GlobalLogUpNodeMachine,
            recursion::{extract_recursion_vk_layout, Kb},
            riscv::{self, air_id, RiscvMachine, RiscvProof},
            vk_bundle::encode_vk_bundle_v3,
            vk_map::{vk_identity, MleVkMap},
        },
        recursion_params_with_128_bits_security,
    },
    primitives::{
        consts::{DIGEST_SIZE, MAX_LOG_NUMBER_OF_CHUNKS, RISCV_NUM_PVS},
        hash_deferred_proof,
    },
};

/// SDK: the stacked height whitelist mode proves at, Pico's own constant.
const LOG_STACKED_HEIGHT: usize = riscv::DEFAULT_LOG_STACKED_HEIGHT;

/// What a sub-proof's public values say of the run it proves: what a deferred node reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RootFacts {
    /// The program's id, as eight words.
    pub program: [u32; 8],
    /// SHA-256 of the bytes the run committed.
    pub committed_digest: [u8; 32],
    /// The digest of the proofs the run itself claimed: zero when it claimed none.
    pub deferred_digest: [u32; 8],
    pub vk_root: [u32; 8],
    pub complete: bool,
}

/// Read [`RootFacts`] from a root. Nothing is verified here.
pub fn root_facts(root: &ProofWithVk) -> Result<RootFacts> {
    let col = RECURSION_PUBLIC_VALUES_COL_MAP;
    let pvs = recursion_public_values(&root.0.public_values).map_err(|e| anyhow!("{e}"))?;
    let words = |idx: &[usize; DIGEST_SIZE]| idx.map(|i| pvs[i].as_canonical_u32());
    Ok(RootFacts {
        program: words(&col.riscv_vk_digest),
        committed_digest: committed_value_digest(pvs).map_err(|e| anyhow!("{e}"))?,
        deferred_digest: words(&col.deferred_proofs_digest),
        vk_root: words(&col.vk_root),
        complete: pvs[col.flag_complete] == Kb::ONE,
    })
}

/// The digest a guest ends on after `verify_pico_proof(program, committed digest)` for each pair
/// in order, starting from zero. The deferred nodes rebuild the same value from the sub-proofs.
pub fn fold_claims<'a>(claims: impl IntoIterator<Item = (&'a [u32; 8], &'a [u8; 32])>) -> [u32; 8] {
    claims
        .into_iter()
        .fold([Kb::ZERO; DIGEST_SIZE], |digest, (program, committed)| {
            hash_deferred_proof(
                &digest,
                &program.map(Kb::from_u32),
                &committed.map(|byte| Kb::from_u32(byte.into())),
            )
        })
        .map(|word| word.as_canonical_u32())
}

/// The whitelist this build proves and verifies under. Loaded once per process.
pub fn shipped_map() -> Result<Arc<MleVkMap>> {
    static MAP: std::sync::OnceLock<Arc<MleVkMap>> = std::sync::OnceLock::new();
    if let Some(map) = MAP.get() {
        return Ok(Arc::clone(map));
    }
    let map = MleVkMap::shipped().map_err(|e| anyhow!("the shipped whitelist: {e}"))?;
    ensure!(
        map.root() == pico_verifier::shipped_vk_root(),
        "the prover's and the verifier's whitelist roots differ"
    );
    Ok(Arc::clone(MAP.get_or_init(|| Arc::new(map))))
}

/// Test-only: host-side checks left out, so that a bad input reaches the part of the proof that
/// has to refuse it. All `false` outside the negative tests.
#[derive(Clone, Copy, Debug, Default)]
pub struct Unchecked {
    /// Leave out the comparison of the sub-proofs with the digest the guest committed.
    pub own: bool,
    /// Also leave out the host-side checks of Pico's `DeferredMachine` and of the tree's seam.
    pub pico_host: bool,
    /// Give the convert leaves the digest the guest committed, not the one the nodes end on.
    pub leaves_carry_guest_digest: bool,
}

pub struct Input<'a> {
    pub elf: &'a [u8],
    /// The program id the caller expects of `elf`: held to the keys as soon as they are made.
    pub program: [u32; 8],
    /// The guest's input: one element per `read_vec`.
    pub stdin: &'a [&'a [u8]],
    /// The complete roots the guest claims, in the order of its claims.
    pub sub_proofs: &'a [ProofWithVk],
    pub chunk_size: u32,
    /// Chunk and recursion proofs in flight at once.
    pub concurrency: NonZeroUsize,
    pub unchecked: Unchecked,
}

pub struct Output {
    /// The COMPRESS proof as the v5 envelope, the bundle that names the program, and the bytes
    /// the guest committed: what `pico_verifier::verify_compress` takes.
    pub envelope: Vec<u8>,
    pub vk_bundle: Vec<u8>,
    pub committed: Vec<u8>,
    pub program: [u32; 8],
}

/// Where a run stopped, and why.
#[derive(Debug)]
pub struct Stopped {
    /// One of the names [`prove`] reports through `stage`.
    pub stage: &'static str,
    pub error: anyhow::Error,
}

impl std::fmt::Display for Stopped {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "stopped at [{}]: {:#}", self.stage, self.error)
    }
}

impl std::error::Error for Stopped {}

// The stages, in order. A refusal names the one it happened in.
pub const KEYGEN: &str = "keygen";
pub const EMULATION: &str = "emulation";
pub const CLAIMS: &str = "claims against sub-proofs";
pub const RISCV: &str = "riscv prove";
pub const GLOBAL_NODES: &str = "global logup nodes";
pub const DEFERRED_NODES: &str = "deferred nodes";
pub const CONVERT: &str = "convert leaves";
pub const TREE: &str = "combine tree";
pub const ROOT_VERIFY: &str = "root verify";
pub const COMPRESS: &str = "compress";

/// Prove `input.elf` on `input.stdin` to COMPRESS in whitelist mode, with `input.sub_proofs` as
/// the proofs the guest claims. `stage` is told each stage as it starts, with a detail to print.
///
/// A panic inside Pico (a witness that cannot be built for a bad child) is returned as an error
/// of the stage it happened in.
pub fn prove(
    input: &Input<'_>,
    stage: &mut dyn FnMut(&'static str, String),
) -> Result<Output, Stopped> {
    let mut at = KEYGEN;
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        run(input, &mut |name, detail| {
            at = name;
            stage(name, detail);
        })
    }));
    match outcome {
        Ok(Ok(output)) => Ok(output),
        Ok(Err(error)) => Err(Stopped { stage: at, error }),
        Err(payload) => Err(Stopped {
            stage: at,
            error: anyhow!("panic: {}", panic_message(&*payload)),
        }),
    }
}

fn run(input: &Input<'_>, stage: &mut dyn FnMut(&'static str, String)) -> Result<Output> {
    let col = RECURSION_PUBLIC_VALUES_COL_MAP;
    let params = recursion_params_with_128_bits_security;
    let map = shipped_map()?;
    let subs = input.sub_proofs;
    refuse_chunk_overrides(
        pico_vm::emulator::riscv::chunk_split::event_limits_off(),
        pico_vm::emulator::riscv::chunk_split::event_limit_scale(),
    )?;

    // ── Keygen ──────────────────────────────────────────────────────────────────────────────
    stage(KEYGEN, String::new());
    let program = Compiler::new(SourceType::RISCV, input.elf)
        .map_err(|e| anyhow!("the ELF does not parse: {e:?}"))?
        .compile();
    // CPU builds only (`splitprove::refuse_gpu_build`). In a `cuda` build this machine keygens
    // and proves on card 0, and the SDK's builder first registers the device pool
    // (`riscv::init_mle_gpu_pool`), binds the card and latches the memory tier; compress then
    // goes through `GpuCompressMachine`. None of that is done here.
    // SDK: `RiscvMachine`, whose keys are this program's, with the concurrency stated so that
    // `PROVE_CONCURRENCY` does not decide it.
    let machine = RiscvMachine::new(Arc::clone(&program), LOG_STACKED_HEIGHT, true)
        .map_err(|e| anyhow!("riscv keygen: {e}"))?
        .with_concurrency(input.concurrency);
    let identity = machine
        .program_identity()
        .ok_or_else(|| anyhow!("the machine has no program"))?;
    let vm_vk = RiscvVmVk::from_identity(machine.vk(), &identity);
    let program_id = vm_vk.digest().map(|word| word.as_canonical_u32());
    ensure!(
        program_id == input.program,
        "the ELF is not the program the caller expects: its keys give another program id"
    );

    // ── The guest's run ─────────────────────────────────────────────────────────────────────
    stage(EMULATION, String::new());
    let mut stdin = EmulatorStdin::new_builder::<KoalaBearPoseidon2>();
    for element in input.stdin {
        stdin.write_slice(element);
    }
    // SDK (`emulate_program`): every option stated, the ladder fit on as in whitelist mode, and
    // every record's digests made final.
    let mut emulated = riscv::emulate_with_opts(
        Arc::clone(&program),
        &stdin.finalize(),
        emulator_opts(input.chunk_size),
    )
    .map_err(|e| anyhow!("the guest did not run to a successful halt: {e}"))?;
    backfill_final_digests(&mut emulated.records);
    let committed = std::mem::take(&mut emulated.committed_bytes);
    let (cycles, chunks) = (emulated.cycles, emulated.chunks);
    let guest_deferred: [u32; DIGEST_SIZE] = emulated
        .records
        .last()
        .ok_or_else(|| anyhow!("the run made no record"))?
        .public_values
        .deferred_proofs_digest;

    // ── The sub-proofs against the digest the guest committed ───────────────────────────────
    // Without this a mismatch shows only when the finished root fails to verify.
    let facts: Vec<RootFacts> = subs.iter().map(root_facts).collect::<Result<_>>()?;
    let given = fold_claims(facts.iter().map(|f| (&f.program, &f.committed_digest)));
    if !input.unchecked.own {
        stage(CLAIMS, format!("{} sub-proof(s)", subs.len()));
        ensure!(
            given == guest_deferred,
            "the digest of the claims the guest committed is not the one the {} sub-proof(s) \
             given rebuild, in this order",
            subs.len()
        );
        for (i, fact) in facts.iter().enumerate() {
            ensure!(
                fact.deferred_digest == [0; DIGEST_SIZE],
                "sub-proof {i} claims proofs itself: a deferred node takes one level only"
            );
        }
    }

    // ── RISC-V ──────────────────────────────────────────────────────────────────────────────
    stage(
        RISCV,
        format!(
            "{cycles} cycle(s), {chunks} chunk(s), {} record(s)",
            emulated.records.len()
        ),
    );
    // SDK (`prove_records`): the shapes checked before proving, the proof verified, and exit
    // code 0 on every chunk. `check_chips_provable` refuses nothing today and is left out.
    machine
        .check_chunk_shapes(&emulated.records)
        .map_err(|e| anyhow!("{e}"))?;
    let bundle = machine
        .prove_owned(std::mem::take(&mut emulated.records))
        .map_err(|e| anyhow!("{e}"))?;
    machine.verify(&bundle).map_err(|e| anyhow!("{e}"))?;
    ensure_exit_code_zero(&bundle)?;
    let RiscvProof {
        vk: riscv_vk,
        chunk_proofs,
        global,
    } = bundle;

    // ── The global LogUp's nodes, which lead the tree ───────────────────────────────────────
    stage(GLOBAL_NODES, String::new());
    let mut global_machine =
        GlobalLogUpNodeMachine::new(params(), &machine.vk().inner.params, true);
    global_machine.set_vk_root(map.root());
    let global_nodes = global_machine
        .prove(
            &vm_vk,
            &chunk_proofs,
            &global,
            // The deferred chain starts at zero: these nodes come before any deferred node.
            [Kb::ZERO; DIGEST_SIZE],
        )
        .map_err(|e| anyhow!("{e:#}"))?;
    // SDK: the nodes' keys are whitelist members.
    ensure_listed(
        &map,
        "a global LogUp node",
        global_nodes.iter().map(|(_, vk)| &**vk),
    )?;

    // ── One deferred node per sub-proof, in claim order ─────────────────────────────────────
    stage(DEFERRED_NODES, format!("{} node(s)", subs.len()));
    let mut deferred = DeferredMachine::new(params(), vm_vk.clone(), true);
    deferred.set_vk_map(Arc::clone(&map));
    if input.unchecked.pico_host {
        deferred.skip_host_checks_for_testing();
    }
    let (nodes, chain_end) = deferred.prove_chain(subs).map_err(|e| anyhow!("{e:#}"))?;
    for (i, node) in nodes.iter().enumerate() {
        deferred
            .verify(node)
            .map_err(|e| anyhow!("node {i}: {e:#}"))?;
    }
    // A sub-proof of another layout than a combine root's (a compress proof) gets a node of
    // another shape, whose key is not a whitelist member: its parent would refuse it later.
    ensure_listed(&map, "a deferred node", nodes.iter().map(|(_, vk)| &**vk))?;

    // ── Convert: the guest's own leaves, carrying the end of the nodes' chain ───────────────
    stage(CONVERT, format!("{} leaf proof(s)", chunk_proofs.len()));
    let mut convert = ConvertMachine::new(riscv_vk, vm_vk.clone(), &chunk_proofs, params(), true)
        .map_err(|e| anyhow!("{e}"))?;
    convert.set_concurrency(input.concurrency);
    // SDK: every convert key a whitelist member before anything is proved under it; the root
    // every recursion proof witnesses.
    ensure_listed(&map, "a convert leaf", convert.pks.iter().map(|e| &*e.3))?;
    convert
        .set_vk_root(map.root())
        .map_err(|e| anyhow!("{e}"))?;
    convert.set_final_deferred_digest(if input.unchecked.leaves_carry_guest_digest {
        guest_deferred.map(Kb::from_u32)
    } else {
        chain_end
    });
    let leaves = convert
        .prove_with_vks(&chunk_proofs)
        .map_err(|e| anyhow!("{e:#}"))?;
    // SDK: each leaf verified under its key.
    for (i, (proof, vk)) in leaves.iter().enumerate() {
        convert
            .engine
            .verify(&**vk, proof)
            .map_err(|e| anyhow!("convert leaf {i} does not verify: {e:?}"))?;
    }

    // ── Combine: global LogUp nodes, deferred nodes, leaves ─────────────────────────────────
    let children = global_nodes.len() + nodes.len() + leaves.len();
    stage(TREE, format!("{children} proof(s) to combine"));
    let mut combine = CombineMachine::new(params(), vm_vk.clone(), true);
    combine.set_concurrency(input.concurrency);
    // SDK: one node key stands for the whitelist's combine leaves before any node is proved.
    let bootstrap = combine
        .bootstrap_node_vk(&convert.pks[0].3)
        .map_err(|e| anyhow!("{e}"))?;
    ensure_listed(&map, "a combine node", std::iter::once(&*bootstrap))?;
    combine.set_vk_map(Arc::clone(&map));
    if input.unchecked.pico_host {
        combine.skip_seam_check_for_testing();
    }
    let mut tree = global_nodes;
    tree.extend(nodes);
    tree.extend(leaves);
    let root = combine.prove_tree(tree).map_err(|e| anyhow!("{e:#}"))?;

    stage(ROOT_VERIFY, String::new());
    combine.verify(&root).map_err(|e| anyhow!("{e:#}"))?;
    let root_pvs = recursion_public_values(&root.0.public_values)
        .map_err(|e| anyhow!("{e}"))?
        .to_vec();
    // SDK (`combine_proof`): the committed bytes hash to the root's digest.
    bind_committed(&root_pvs, &committed)?;
    // The root closed on the digest the guest committed, which the sub-proofs rebuild.
    let root_deferred: [u32; DIGEST_SIZE] = col
        .deferred_proofs_digest
        .map(|i| root_pvs[i].as_canonical_u32());
    ensure!(
        root_deferred == guest_deferred && root_deferred == given,
        "the root's digest of claimed proofs is not the one the sub-proofs rebuild"
    );

    // ── Compress ────────────────────────────────────────────────────────────────────────────
    stage(COMPRESS, String::new());
    let mut compress = CompressMachine::new(
        compress_params_with_128_bits_security(),
        vm_vk.clone(),
        true,
    );
    compress.set_vk_map(Arc::clone(&map));
    // SDK (`compress_root`): the compress key looked up in the whitelist before proving.
    let layout = extract_recursion_vk_layout(&root.1, Some(&root.0));
    let compress_vk = compress.preregister(&layout).map_err(|e| anyhow!("{e}"))?;
    ensure_listed(&map, "the compress proof", std::iter::once(&*compress_vk))?;
    let proof = compress.prove(root).map_err(|e| anyhow!("{e:#}"))?;
    compress.verify(&proof).map_err(|e| anyhow!("{e:#}"))?;
    // SDK (`compress_proof`): the committed bytes bound to the compress proof, which carries the
    // root's public values unchanged.
    let compress_pvs =
        recursion_public_values(&proof.0.public_values).map_err(|e| anyhow!("{e}"))?;
    bind_committed(compress_pvs, &committed)?;
    ensure!(
        compress_pvs == root_pvs.as_slice(),
        "the compress proof does not carry the root's public values"
    );

    let envelope = MleCompressProofV5::from_proof(&proof.0, &proof.1)
        .and_then(|body| encode_compress_v5(&body))
        .map_err(|e| anyhow!("{e}"))?;
    let vk_bundle = encode_vk_bundle_v3(&vm_vk, &map).map_err(|e| anyhow!("{e}"))?;
    Ok(Output {
        envelope,
        vk_bundle,
        committed,
        program: program_id,
    })
}

/// SDK (`ProverBuilder::build`): `CHUNK_EVENT_LIMITS_OFF` and a `CHUNK_EVENT_LIMIT_SCALE` above
/// 1 move where chunks end and let a chunk's memory events outgrow its tables. The SDK's builder
/// refuses both before it makes anything, and so does this path.
fn refuse_chunk_overrides(limits_off: bool, scale: f64) -> Result<()> {
    ensure!(
        !limits_off && scale <= 1.0,
        "CHUNK_EVENT_LIMITS_OFF and CHUNK_EVENT_LIMIT_SCALE change where chunks end, and the \
         prover refuses them; unset them"
    );
    Ok(())
}

fn ensure_listed<'a>(
    map: &MleVkMap,
    what: &str,
    vks: impl Iterator<Item = &'a pico_mle_core::keygen::types::MultiStarkVerifyingKey<riscv::Sc>>,
) -> Result<()> {
    for vk in vks {
        if map.find(&vk_identity(vk)).is_none() {
            bail!("the key of {what} is not in the whitelist");
        }
    }
    Ok(())
}

/// SDK `emulator_opts(chunk_size).with_ladder_fit(true)`: every option stated, so that no
/// environment variable decides one.
fn emulator_opts(chunk_size: u32) -> EmulatorOpts {
    EmulatorOpts {
        chunk_size,
        chunk_batch_size: 1,
        max_cycles: Some(u64::from(chunk_size) * (2u64 << MAX_LOG_NUMBER_OF_CHUNKS)),
        cycle_tracker: false,
        cost_estimator: false,
        snapshot_main: SnapshotMainMode::Interpreter,
        replay_workers: ReplayWorkers::Interpreter,
        ladder_fit: true,
    }
}

/// SDK `binding::backfill_final_digests`: the halt's two digests in every record that has them.
fn backfill_final_digests(records: &mut [EmulationRecord]) {
    let Some(last) = records.last() else {
        return;
    };
    let committed = last.public_values.committed_value_digest;
    let deferred = last.public_values.deferred_proofs_digest;
    for pvs in records.iter_mut().map(|record| &mut record.public_values) {
        if pvs.committed_value_digest.iter().any(|&w| w != 0) {
            pvs.committed_value_digest = committed;
        }
        if pvs.deferred_proofs_digest.iter().any(|&w| w != 0) {
            pvs.deferred_proofs_digest = deferred;
        }
    }
}

/// SDK `binding::ensure_exit_code_zero`: every copy of the RISC-V public values in every chunk.
fn ensure_exit_code_zero(bundle: &RiscvProof) -> Result<()> {
    const PV_AIRS: [usize; 5] = [
        air_id::GLOBAL,
        air_id::CPU,
        air_id::ECALL,
        air_id::MEM_INIT,
        air_id::MEM_FINAL,
    ];
    for (chunk, proof) in bundle.chunk_proofs.iter().enumerate() {
        for id in PV_AIRS {
            let Some(copy) = proof.public_values.get(id).filter(|pvs| !pvs.is_empty()) else {
                ensure!(
                    id != air_id::GLOBAL,
                    "chunk {chunk}: no Global copy of the RISC-V public values"
                );
                continue;
            };
            ensure!(
                copy.len() >= RISCV_NUM_PVS,
                "chunk {chunk}: a copy of the RISC-V public values has no exit code"
            );
            let pvs: &PublicValues<Word<Kb>, Kb> = copy[..RISCV_NUM_PVS].borrow();
            let exit_code = pvs.exit_code.as_canonical_u32();
            ensure!(exit_code == 0, "chunk {chunk}: exit code {exit_code}");
        }
    }
    Ok(())
}

/// SDK `binding::rebind`: the bytes hash to the digest the proof attests to.
fn bind_committed(pvs: &[Kb], committed: &[u8]) -> Result<()> {
    let digest = committed_value_digest(pvs).map_err(|e| anyhow!("{e}"))?;
    ensure!(
        committed_values_bound(committed, &digest),
        "the committed bytes do not hash to the proof's committed digest"
    );
    Ok(())
}

fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    payload
        .downcast_ref::<&str>()
        .map(|message| message.to_string())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "a panic with a non-string payload".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_variables_that_move_chunk_ends_are_refused() {
        refuse_chunk_overrides(false, 1.0).unwrap();
        refuse_chunk_overrides(false, 0.5).unwrap();
        for (limits_off, scale) in [(true, 1.0), (false, 1.5), (true, 2.0)] {
            let e = refuse_chunk_overrides(limits_off, scale).unwrap_err();
            assert!(e.to_string().contains("CHUNK_EVENT_LIMITS_OFF"), "{e}");
        }
    }

    #[test]
    fn the_fold_depends_on_every_claim_and_on_the_order() {
        let (a, b) = ([1u32; 8], [2u32; 8]);
        let (x, y) = ([3u8; 32], [4u8; 32]);
        assert_eq!(fold_claims([]), [0; 8]);
        let one = fold_claims([(&a, &x)]);
        assert_ne!(one, [0; 8]);
        assert_ne!(one, fold_claims([(&b, &x)]));
        assert_ne!(one, fold_claims([(&a, &y)]));
        let two = fold_claims([(&a, &x), (&a, &y)]);
        assert_ne!(two, one);
        assert_ne!(two, fold_claims([(&a, &y), (&a, &x)]));
    }

    /// The program is held to the id the caller expects when its keys are made: before its
    /// guest is run, and long before anything is proved.
    #[test]
    #[cfg(pico_lean_embedded_elf)]
    fn another_program_than_expected_stops_at_keygen() {
        let input = Input {
            elf: crate::vkey::Program::Agg.embedded_elf().unwrap(),
            program: [0; 8],
            stdin: &[],
            sub_proofs: &[],
            chunk_size: 1 << 23,
            concurrency: NonZeroUsize::MIN,
            unchecked: Unchecked::default(),
        };
        let mut stages = Vec::new();
        let stopped = prove(&input, &mut |name, _| stages.push(name))
            .err()
            .expect("stopped");
        assert_eq!(stopped.stage, KEYGEN);
        assert_eq!(stages, [KEYGEN]);
        let why = stopped.error.to_string();
        assert!(why.contains("not the program the caller expects"), "{why}");
    }

    /// The tree's own comparison of the sub-proofs with the digest the guest committed, on the
    /// leaf proofs of a real split (`PICO_LEAN_PROVED_SPLIT`: the `--out` directory of a
    /// finished `prove --split` of two or more leaves made with the embedded guests). Each case
    /// stops before anything is proved.
    #[test]
    #[ignore = "needs PICO_LEAN_PROVED_SPLIT"]
    fn real_leaf_proofs_the_tree_refuses_what_the_guest_does_not_claim() {
        use crate::vkey::{vkey_of_elf, Program};
        let Some(out) = std::env::var_os("PICO_LEAN_PROVED_SPLIT") else {
            eprintln!(
                "not run: PICO_LEAN_PROVED_SPLIT has to name the --out directory of a finished \
                 `prove --split` of two or more leaves"
            );
            return;
        };
        let dir = std::path::PathBuf::from(out).join("private/split");
        let checked = crate::split::load(&dir, 23).unwrap();
        let request = checked.request.encode();
        let roots = || -> Vec<ProofWithVk> {
            checked
                .leaves
                .iter()
                .map(|l| {
                    let file = crate::leaf::leaf_dir(&dir, &l.units).join(crate::splitprove::ROOT);
                    let envelope = std::fs::read(file).unwrap();
                    pico_verifier::envelope::decode_root_proof_v3(&envelope).unwrap()
                })
                .collect()
        };
        let elf = Program::Agg.embedded_elf().unwrap();
        let id = hex::decode(&vkey_of_elf(elf).unwrap()[2..]).unwrap();
        let program: [u32; 8] =
            std::array::from_fn(|i| u32::from_be_bytes(id[i * 4..i * 4 + 4].try_into().unwrap()));
        let stopped = |sub_proofs: &[ProofWithVk]| {
            let input = Input {
                elf,
                program,
                stdin: &[&request],
                sub_proofs,
                chunk_size: 1 << 23,
                concurrency: NonZeroUsize::MIN,
                unchecked: Unchecked::default(),
            };
            let stopped = prove(&input, &mut |_, _| {}).err().expect("stopped");
            (stopped.stage, stopped.error.to_string())
        };

        // Another order than the guest claims them in.
        let mut exchanged = roots();
        exchanged.swap(0, 1);
        let (stage, why) = stopped(&exchanged);
        assert_eq!(stage, CLAIMS, "{why}");
        assert!(why.contains("is not the one the"), "{why}");
        // One left out.
        let mut fewer = roots();
        fewer.pop();
        let (stage, why) = stopped(&fewer);
        assert_eq!(stage, CLAIMS, "{why}");
        assert!(why.contains("is not the one the"), "{why}");
        // A sub-proof that claims proofs itself: the claims still fold to the guest's digest,
        // and the node could take one level only.
        let mut nested = roots();
        let values = nested[1]
            .0
            .public_values
            .iter_mut()
            .find(|set| recursion_public_values(&[set.to_vec()]).is_ok())
            .expect("a root has the recursion's public values");
        values[RECURSION_PUBLIC_VALUES_COL_MAP.deferred_proofs_digest[0]] += Kb::ONE;
        let (stage, why) = stopped(&nested);
        assert_eq!(stage, CLAIMS, "{why}");
        assert!(why.contains("sub-proof 1 claims proofs itself"), "{why}");
    }
}
