//! The committed ELFs in Pico's emulator against the native checks of the statement crate.
//!
//! For every way of cutting a fixture's private units into leaves:
//!
//! - the leaf ELF commits, for each leaf, the record the native `check_leaf` returns, byte for
//!   byte, and claims nothing;
//! - the aggregator ELF commits the statement the native `aggregate` returns, which is the
//!   statement the single-run ELF commits and the native single-run check returns;
//! - the digest of claims the aggregator ELF commits at its halt is the fold, in leaf order, of
//!   (the id of the committed leaf ELF, the SHA-256 of the bytes that leaf's run committed).
//!   So the aggregator ELF claims exactly these leaf runs, each once and in order, and the leaf
//!   id inside it is the committed leaf ELF's.

mod common;

use common::*;
use pico_lean_elf_tests::{emulate, host::Case, Guest, CHUNK_SIZE};
use pico_prover::{Prover, Stdin};

/// The cuts the aggregator ELF is run on, of all `cuts`: every cut into at most three leaves,
/// the cut with one unit a leaf, and about `sample` others spread over the rest.
fn aggregator_cuts(cuts: &[Vec<usize>], units: usize, sample: usize) -> Vec<Vec<usize>> {
    let step = (cuts.len() / sample).max(1);
    cuts.iter()
        .enumerate()
        .filter(|(i, cut)| cut.len() <= 2 || cut.len() == units - 1 || i % step == 0)
        .map(|(_, cut)| cut.clone())
        .collect()
}

#[test]
fn every_cut_of_the_chain_through_the_elfs() {
    let case = Case::fixture("Chain", "Priv.target");
    let units = case.units.len();
    let single = single_both_ways(&case);

    // Every leaf of every cut: each range of units, natively and through the leaf ELF.
    let ranges = every_range(units);
    let leaves = leaves_both_ways(&case, &ranges);
    assert!(
        leaves.values().all(|leaf| leaf.is_some()),
        "every leaf of the honest proof is accepted"
    );

    // Every cut through the native aggregator, which the aggregator ELF is then held to on
    // every cut into at most three leaves and on a sample of the finer ones.
    let cuts = every_cut(units);
    assert!(
        in_parallel(&cuts, |cut| cut_natively(&case, &leaves, cut, &single))
            .iter()
            .all(|accepted| *accepted)
    );
    let through_the_elf = aggregator_cuts(&cuts, units, 400);
    let rows = in_parallel(&through_the_elf, |cut| {
        cut_through_the_aggregator(&case, &leaves, cut, &single).expect("every leaf is accepted")
    });

    eprintln!(
        "Chain: {units} private units; the single-run ELF {} cycles; {} leaves agree between \
         the leaf ELF and the native check; {} cuts agree natively; {} of them through the \
         aggregator ELF",
        single.cycles,
        ranges.len(),
        cuts.len(),
        rows.len()
    );
    write_cycles("chain", &single, &leaves, &rows);
}

/// The emulator of these tests counts as `pico-lean` does: the SDK's `execute_chunked`, which
/// `prove --execute-only` reports, gives the same cycles, chunks and committed bytes.
#[test]
fn the_emulator_here_is_the_one_the_cli_executes_with() {
    let case = Case::fixture("Chain", "Priv.target");
    let inputs = case.single_input();
    let here = emulate(&elfs().single, &inputs).unwrap();
    let mut stdin = Stdin::new();
    for element in &inputs {
        stdin.write_bytes(element);
    }
    let sdk = Prover::builder(&Guest::Single.elf())
        .shipped_whitelist()
        .chunk_size(CHUNK_SIZE)
        .execute_chunked(stdin)
        .unwrap();
    assert_eq!(
        (here.cycles, here.chunks, &here.committed),
        (sdk.cycles, sdk.chunks, &sdk.committed_bytes)
    );
}
