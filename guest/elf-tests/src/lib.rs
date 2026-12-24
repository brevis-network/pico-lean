//! Support for the tests of the three committed guest ELFs (`guest/elf/`): reading an ELF as
//! the prover reads it, its program id, and runs in Pico's emulator, with no proof.
//!
//! The tests are in `tests/`:
//!
//! - `ids`: the leaf id the aggregator's source holds is the id of the committed leaf ELF;
//! - `halt`: each ELF ends through the SDK's halt, which commits the output and the digest of
//!   the claims, and nothing else can;
//! - `emulated`: the ELFs against the native checks of the statement crate, on every cut of a
//!   fixture; the refusals; the chain of claims the aggregator commits.

pub mod host;
pub mod text;

use std::{path::PathBuf, sync::Arc};

use pico_lean_statement::Claim;
use pico_mle_core::p3_field::{PrimeCharacteristicRing, PrimeField32};
use pico_vm::{
    compiler::riscv::{
        compiler::{Compiler, SourceType},
        program::Program,
    },
    configs::stark_config::KoalaBearPoseidon2,
    emulator::{
        opts::{EmulatorOpts, ReplayWorkers, SnapshotMainMode},
        stdin::EmulatorStdin,
    },
    mle::machine::{recursion::Kb, riscv, vk_bundle::riscv_vm_vk_for_elf},
    primitives::{consts::MAX_LOG_NUMBER_OF_CHUNKS, hash_deferred_proof},
};
use sha2::{Digest, Sha256};

/// The leaf id as the aggregator's source holds it: the very file the aggregator compiles.
mod agg_source {
    include!("../../agg/src/leaf_id.rs");
}
pub use agg_source::LEAF_ID;

/// The chunk size `pico-lean` proves with unless told otherwise.
pub const CHUNK_SIZE: u32 = 1 << 23;

/// One of the four guest programs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Guest {
    /// Checks a whole export in one run.
    Single,
    /// Checks a whole export in one run with both checkers (`--checker both`).
    Both,
    /// Checks one segment of the private declarations.
    Leaf,
    /// Claims every leaf and commits the statement.
    Agg,
}

impl Guest {
    pub const ALL: [Guest; 4] = [Guest::Single, Guest::Both, Guest::Leaf, Guest::Agg];

    pub fn file_name(self) -> &'static str {
        match self {
            Guest::Single => "pico-lean-guest.elf",
            Guest::Both => "pico-lean-guest-both.elf",
            Guest::Leaf => "pico-lean-leaf.elf",
            Guest::Agg => "pico-lean-agg.elf",
        }
    }

    /// The committed ELF, `guest/elf/<file name>`.
    pub fn path(self) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../elf")
            .join(self.file_name())
    }

    pub fn elf(self) -> Vec<u8> {
        let path = self.path();
        std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    }
}

pub fn sha256(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

/// The program as the prover compiles it from an ELF.
pub fn compile(elf: &[u8]) -> Arc<Program> {
    Compiler::new(SourceType::RISCV, elf)
        .unwrap_or_else(|e| panic!("the ELF does not parse: {e:?}"))
        .compile()
}

/// The program id of an ELF in whitelist mode, as eight words: what `pico-lean vkey` prints,
/// what a proof's public values name, and what `verify_pico_proof` takes.
pub fn program_id(elf: &[u8]) -> [u32; 8] {
    let vk = riscv_vm_vk_for_elf(elf).unwrap_or_else(|e| panic!("{e}"));
    vk.vm_vk().digest().map(|word| word.as_canonical_u32())
}

/// A program id as `pico-lean vkey` prints it: `0x`, then each word as eight hex digits.
pub fn id_hex(id: &[u32; 8]) -> String {
    let words: String = id.iter().map(|word| format!("{word:08x}")).collect();
    format!("0x{words}")
}

/// A finished run of a guest in the emulator.
#[derive(Debug, Clone)]
pub struct Run {
    pub cycles: u64,
    pub chunks: u32,
    /// The bytes the guest committed.
    pub committed: Vec<u8>,
    /// The digest of the claims the guest made, as its halt committed it: zero for a guest that
    /// made none.
    pub deferred_digest: [u32; 8],
}

/// A run that did not end in a successful halt.
#[derive(Debug, Clone)]
pub struct Refused {
    /// The guest's exit code, when it halted with one: 101 for a panic.
    pub exit_code: Option<u32>,
    pub message: String,
}

/// The emulator's options as the SDK states them for a whitelist-mode prover.
fn emulator_opts() -> EmulatorOpts {
    EmulatorOpts {
        chunk_size: CHUNK_SIZE,
        chunk_batch_size: 1,
        max_cycles: Some(u64::from(CHUNK_SIZE) * (2u64 << MAX_LOG_NUMBER_OF_CHUNKS)),
        cycle_tracker: false,
        cost_estimator: false,
        snapshot_main: SnapshotMainMode::Interpreter,
        replay_workers: ReplayWorkers::Interpreter,
        ladder_fit: true,
    }
}

/// Run `program` on `inputs`, one element per `read_vec` of the guest. A successful run halted
/// with exit code zero after committing the SHA-256 of its output and the digest of its claims.
pub fn emulate(program: &Arc<Program>, inputs: &[Vec<u8>]) -> Result<Run, Refused> {
    let mut stdin = EmulatorStdin::new_builder::<KoalaBearPoseidon2>();
    for element in inputs {
        stdin.write_slice(element);
    }
    let stdin = stdin.finalize();
    let program = Arc::clone(program);
    let out = std::panic::catch_unwind(move || {
        riscv::emulate_with_opts(program, &stdin, emulator_opts())
    })
    .map_err(|panic| Refused {
        exit_code: None,
        message: format!(
            "the emulator aborted: {}",
            panic
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_default()
        ),
    })?
    .map_err(|e| Refused {
        exit_code: match &e {
            riscv::EmulateError::Emulation(e) => e.exit_code(),
            _ => None,
        },
        message: e.to_string(),
    })?;

    // The halt's two commitments, as the last record carries them. Records before it hold
    // zeros or the same values.
    let last = &out
        .records
        .last()
        .expect("a run has a record")
        .public_values;
    assert_eq!(last.exit_code, 0, "a successful run exits with zero");
    for record in &out.records {
        let pv = &record.public_values;
        for (field, end) in [
            (pv.committed_value_digest, last.committed_value_digest),
            (pv.deferred_proofs_digest, last.deferred_proofs_digest),
        ] {
            assert!(field == [0; 8] || field == end, "a digest changed mid-run");
        }
    }
    let committed_digest: Vec<u8> = last
        .committed_value_digest
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    assert_eq!(
        committed_digest,
        sha256(&out.committed_bytes),
        "the halt committed the SHA-256 of the output"
    );
    Ok(Run {
        cycles: out.cycles,
        chunks: out.chunks,
        committed: out.committed_bytes,
        deferred_digest: last.deferred_proofs_digest,
    })
}

/// The digest a guest ends on after `verify_pico_proof` for each claim in order, from zero:
/// what the deferred nodes of a proof rebuild from the sub-proofs.
pub fn fold_claims(claims: &[Claim]) -> [u32; 8] {
    claims
        .iter()
        .fold([Kb::ZERO; 8], |digest, claim| {
            hash_deferred_proof(
                &digest,
                &claim.leaf_id.map(Kb::from_u32),
                &claim.record_digest.map(|byte| Kb::from_u32(byte.into())),
            )
        })
        .map(|word| word.as_canonical_u32())
}
