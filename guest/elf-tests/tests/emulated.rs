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
use pico_lean_elf_tests::{emulate, host::Case, Guest, Run, CHUNK_SIZE};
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

/// Every leaf of every cut of `case` natively and through the leaf ELF; every cut through the
/// native aggregator; and the aggregator ELF on every cut into at most three leaves, the cut
/// with one unit a leaf, and about `sample` of the others. Returns the single run.
fn every_cut_through_the_elfs(name: &str, case: &Case, sample: usize) -> Run {
    let units = case.units.len();
    let single = single_both_ways(case);

    let ranges = every_range(units);
    let leaves = leaves_both_ways(case, &ranges);
    let refused = leaves.values().filter(|leaf| leaf.is_none()).count();

    let cuts = every_cut(units);
    let accepted = in_parallel(&cuts, |cut| cut_natively(case, &leaves, cut, &single))
        .iter()
        .filter(|accepted| **accepted)
        .count();
    let rows: Vec<String> = in_parallel(&aggregator_cuts(&cuts, units, sample), |cut| {
        cut_through_the_aggregator(case, &leaves, cut, &single)
    })
    .into_iter()
    .flatten()
    .collect();

    eprintln!(
        "{name}: {units} private units; the single-run ELF {} cycles in {} chunk(s); {} of {} \
         leaves accepted, with the same record, by the leaf ELF and the native check, the other \
         {refused} refused by both; {accepted} of {} cuts have all their leaves accepted and \
         give the single-run statement natively; {} of them through the aggregator ELF",
        single.cycles,
        single.chunks,
        ranges.len() - refused,
        ranges.len(),
        cuts.len(),
        rows.len()
    );
    assert!(accepted > 0 && !rows.is_empty());
    write_cycles(name, &single, &leaves, &rows);
    single
}

#[test]
fn every_cut_of_the_chain_through_the_elfs() {
    let case = Case::fixture("Chain", "Priv.target");
    every_cut_through_the_elfs("chain", &case, 400);
    // The honest proof of the fixture is accepted however it is cut.
    let units = case.units.len();
    let leaves = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("chain-leaves.tsv"),
    )
    .unwrap();
    assert_eq!(leaves.lines().count() - 2, units * (units + 1) / 2);
}

/// Two more fixtures, cut every way. `W` passes only while a private theorem is an axiom: the
/// guests seal a checked theorem, so the single run and every cut accept it. `UnfoldDef` is the
/// proof that unfolds a definition, which a later leaf holds with its value.
#[test]
fn every_cut_of_the_sealing_fixtures_through_the_elfs() {
    for (fixture, target) in [("W", "Priv.w"), ("UnfoldDef", "Priv.target")] {
        let case = Case::fixture(fixture, target);
        let name = fixture.to_lowercase();
        every_cut_through_the_elfs(&name, &case, 400);
        let units = case.units.len();
        let leaves = std::fs::read_to_string(
            std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-leaves.tsv")),
        )
        .unwrap();
        assert_eq!(leaves.lines().count() - 2, units * (units + 1) / 2);
    }
}

/// The same on real proofs, when their files are given: `PICO_LEAN_SPLIT_OUT` holds the `--out`
/// directories of finished `pico-lean prove --execute-only` runs, separated by `:`, and
/// `PICO_LEAN_CACHE` the cache directory those runs used. Each proof is cut every way here with
/// the statement crate's reference functions, as the fixture is. Skipped when the variable is
/// not set.
#[test]
fn every_cut_of_the_given_proofs_through_the_elfs() {
    let Some((outs, cache)) = given_runs() else {
        return;
    };
    for out in outs {
        let case = Case::from_cli_run(&out, &cache);
        let name = out
            .parent()
            .and_then(|dir| dir.file_name())
            .map_or("proof".into(), |name| name.to_string_lossy().into_owned());
        let single = every_cut_through_the_elfs(&name, &case, 400);
        // What the run itself committed, if it executed the single-run guest.
        if let Ok(committed) = std::fs::read(out.join("public/committed.bin")) {
            assert_eq!(
                single.committed, committed,
                "{name}: against the run's committed.bin"
            );
        }
    }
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
