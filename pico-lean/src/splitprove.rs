//! Where the proofs of a split are made: one proof per leaf, then the aggregator's over them.
//!
//! NOT IN THIS BUILD. The leaf and aggregator guest programs do not exist yet, so the two
//! functions that prove, [`prove_leaf`] and [`prove_aggregator`], only say so. Everything
//! around them is in place: [`prove`] walks a checked split, hands each leaf's input and then
//! the aggregator's to them, and returns what `prove.rs` writes to `public/`. Each of the two
//! takes bytes and returns bytes, so that either Pico's SDK or a tree built from `pico-vm` can
//! sit behind it.

use std::path::Path;

use anyhow::{bail, ensure, Context, Result};

use crate::{leaf, split::Checked};

/// One leaf's proof: its complete combine root with the key it verifies under, as the
/// envelope Pico's SDK exports for a root (`Proof::export_v3`), and the bytes the run committed.
pub struct LeafProof {
    pub root_envelope: Vec<u8>,
    pub committed: Vec<u8>,
}

/// The proof of a split: the aggregator's COMPRESS proof, the bundle that names the
/// aggregator's program id, and the bytes the aggregator committed. The three files of
/// `public/`, as for an unsplit proof.
pub struct AggregatorProof {
    pub envelope: Vec<u8>,
    pub vk_bundle: Vec<u8>,
    pub committed: Vec<u8>,
}

const NO_GUESTS: &str = "this build has no leaf or aggregator guest program";

/// Prove one leaf: the leaf guest on the four vectors of `input` (salt, request, export,
/// witness, in that order on its stdin), in whitelist mode, to its complete combine root.
///
/// To come: the SDK's `Prover::prove` on the leaf ELF, then `Proof::export_v3`.
pub fn prove_leaf(input: [&[u8]; 4]) -> Result<LeafProof> {
    let _ = input;
    bail!("{NO_GUESTS}")
}

/// Prove the aggregator: the aggregator guest on `request` (its one input vector), with one
/// deferred node per claim over `leaf_roots`, the leaves' root envelopes in the order of the
/// request's leaves, to COMPRESS.
///
/// To come: the SDK's entry point for a run with sub-proofs; until the pinned Pico has one, the
/// tree built from `pico-vm` (emulate, prove the chunks, one deferred node per root, the
/// combine tree with the chain's end in every convert leaf, compress).
pub fn prove_aggregator(request: &[u8], leaf_roots: &[Vec<u8>]) -> Result<AggregatorProof> {
    let _ = (request, leaf_roots);
    bail!("{NO_GUESTS}")
}

/// Prove a split whose native check passed: every leaf, each held to the record its native run
/// returned, then the aggregator over the leaves' roots. `dir` is `private/split/`, where the
/// leaf prechecks left each leaf's input; the salts in those files are the ones in the records.
pub fn prove(checked: &Checked, dir: &Path) -> Result<AggregatorProof> {
    let mut roots = Vec::with_capacity(checked.leaves.len());
    for (i, done) in checked.leaves.iter().enumerate() {
        let input = leaf::read_input(&leaf::leaf_dir(dir, &done.units))
            .with_context(|| format!("the input of leaf {}", i + 1))?;
        let proof = prove_leaf([&input[0], &input[1], &input[2], &input[3]])?;
        ensure!(
            proof.committed == done.checked.record.encode(),
            "leaf {} committed another record than its native check returned",
            i + 1
        );
        roots.push(proof.root_envelope);
    }
    let proof = prove_aggregator(&checked.request.encode(), &roots)?;
    ensure!(
        proof.committed == checked.statement.encode(),
        "the aggregator committed another statement than its native check returned"
    );
    Ok(proof)
}

#[cfg(test)]
mod tests {
    #[test]
    fn nothing_is_proved_without_the_guests() {
        let e = super::prove_leaf([&[], &[], &[], &[]]).err().unwrap();
        assert!(e.to_string().contains("no leaf or aggregator guest"));
        let e = super::prove_aggregator(&[], &[]).err().unwrap();
        assert!(e.to_string().contains("no leaf or aggregator guest"));
    }
}
