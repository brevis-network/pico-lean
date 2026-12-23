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

use std::collections::HashSet;

use common::*;
use pico_lean_elf_tests::{
    emulate, fold_claims,
    host::{fixture, leaf_main, salt_of, Case},
    sha256, Guest, Run, CHUNK_SIZE,
};
use pico_lean_statement::{
    build_leaf_witness, leaf_input_elements, pubenv::LeafPruned, Claim, PublicStatement,
};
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
/// with one unit a leaf, and about `sample` of the others. `expected` is the statement a
/// verifier computes for the case: the single run commits it when it accepts, and every cut
/// commits it under the split checker's identity. Returns the single run, `None` when the
/// single run refuses the case (natively and through its ELF).
fn every_cut_through_the_elfs(
    name: &str,
    case: &Case,
    expected: &PublicStatement,
    sample: usize,
) -> Option<Run> {
    let units = case.units.len();
    let single = match case.single_native() {
        Ok(statement) => {
            assert_eq!(&statement, expected, "the single run, natively");
            Some(single_both_ways(case))
        }
        Err(_) => {
            refuses(
                emulate(&elfs().single, &case.single_input()),
                "the single-run ELF",
            );
            None
        }
    };
    let expected = expected.clone().with_split_checker().encode();

    let ranges = every_range(units);
    let leaves = leaves_both_ways(case, &ranges);
    let refused = leaves.values().filter(|leaf| leaf.is_none()).count();

    let cuts = every_cut(units);
    let accepted = in_parallel(&cuts, |cut| cut_natively(case, &leaves, cut, &expected))
        .iter()
        .filter(|accepted| **accepted)
        .count();
    let rows: Vec<String> = in_parallel(&aggregator_cuts(&cuts, units, sample), |cut| {
        cut_through_the_aggregator(case, &leaves, cut, &expected)
    })
    .into_iter()
    .flatten()
    .collect();

    eprintln!(
        "{name}: {units} private units; the single-run ELF {}; {} of {} \
         leaves accepted, with the same record, by the leaf ELF and the native check, the other \
         {refused} refused by both; {accepted} of {} cuts have all their leaves accepted and \
         give the expected statement natively; {} of them through the aggregator ELF",
        single
            .as_ref()
            .map_or("refuses it".to_string(), |s| format!(
                "{} cycles in {} chunk(s)",
                s.cycles, s.chunks
            )),
        ranges.len() - refused,
        ranges.len(),
        cuts.len(),
        rows.len()
    );
    assert!(accepted > 0 && !rows.is_empty());
    write_cycles(name, single.as_ref(), &leaves, &rows);
    single
}

/// The statement a verifier computes for the fixture `name` with the target of `case`.
fn verifier_expects(name: &str, target: &str, case: &Case) -> PublicStatement {
    PublicStatement::expected(
        &fixture(name),
        target,
        case.tree.root(),
        &case.request.axiom_whitelist,
    )
    .unwrap()
}

#[test]
fn every_cut_of_the_chain_through_the_elfs() {
    let case = Case::fixture("Chain", "Priv.target");
    let expected = verifier_expects("Chain", "Priv.target", &case);
    every_cut_through_the_elfs("chain", &case, &expected, 400).expect("the single run accepts");
    // The honest proof of the fixture is accepted however it is cut.
    let units = case.units.len();
    let leaves = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("chain-leaves.tsv"),
    )
    .unwrap();
    assert_eq!(leaves.lines().count() - 2, units * (units + 1) / 2);
}

/// Two more fixtures, cut every way. `W` passes only while a private theorem is an axiom: the
/// single run does not seal and refuses it, natively and through its ELF; a leaf seals a checked
/// theorem, so every cut accepts it, with the statement a verifier expects. `UnfoldDef` is the
/// proof that unfolds a definition, which a later leaf holds with its value; the single run and
/// every cut accept it.
#[test]
fn every_cut_of_the_sealing_fixtures_through_the_elfs() {
    for (fixture, target, single_accepts) in
        [("W", "Priv.w", false), ("UnfoldDef", "Priv.target", true)]
    {
        let case = Case::fixture(fixture, target);
        let name = fixture.to_lowercase();
        let expected = verifier_expects(fixture, target, &case);
        let single = every_cut_through_the_elfs(&name, &case, &expected, 400);
        assert_eq!(
            single.is_some(),
            single_accepts,
            "{fixture}: the single run"
        );
        let units = case.units.len();
        let leaves = std::fs::read_to_string(
            std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-leaves.tsv")),
        )
        .unwrap();
        assert_eq!(leaves.lines().count() - 2, units * (units + 1) / 2);
    }
}

/// What can still make a run in several parts accept a proof the single run refuses, with
/// sealing: a leaf that is not given a definition which a declaration it assumes refers to.
/// `WDefs` has `reach_zero := reach_in`, `reach_in := Reach.intro zero` and a theorem `w` that is
/// refused while both values are in reach. The ELFs do here what the native checks do: the
/// single run and the honest second leaf are refused; the second leaf without the record of
/// `reach_in` is accepted, and the aggregator accepts the pair. Accepted by decision (a leaf is
/// given only what its checks look up, and what is derived with a constant of unknown value
/// holds for any value); this test is here so that a change of it is deliberate.
#[test]
fn a_leaf_without_a_definition_its_assumptions_name_is_accepted_by_the_elfs() {
    let elfs = elfs();
    let case = Case::fixture("WDefs", "Priv.t");
    case.single_native().expect_err("the single run");
    refuses(
        emulate(&elfs.single, &case.single_input()),
        "the single-run ELF",
    );

    let (first_units, second_units) = (0..3, 3..case.units.len());
    assert_eq!(case.unit_of("Priv.w"), 3);
    let (first, first_run) = leaf_both_ways(&case, &first_units).expect("an honest leaf");
    assert!(
        leaf_both_ways(&case, &second_units).is_none(),
        "the honest second leaf is refused, natively and by the leaf ELF"
    );

    // The second leaf's export without the record that declares `reach_in`.
    let honest = case.leaf(&second_units);
    let records: Vec<serde_json::Value> = honest
        .export
        .split(|byte| *byte == b'\n')
        .filter(|line| !line.is_empty())
        .map(|line| serde_json::from_slice(line).unwrap())
        .collect();
    let name = records
        .iter()
        .find(|r| r["str"]["str"] == "reach_in")
        .expect("the name reach_in")["in"]
        .clone();
    let mut export = Vec::new();
    for record in records.iter().filter(|r| r["def"]["name"] != name) {
        export.extend_from_slice(record.to_string().as_bytes());
        export.push(b'\n');
    }
    assert!(export.len() < honest.export.len());
    let assumed: HashSet<Vec<u8>> = first.established.iter().map(|e| e.key.clone()).collect();
    let witness = build_leaf_witness(&case.tree, &export, &assumed).unwrap();
    let salt = salt_of(&second_units);
    let inputs = leaf_input_elements(&salt, &case.request, &export, &witness).unwrap();
    let run = emulate(&elfs.leaf, &inputs).expect("the leaf ELF accepts it");
    assert_eq!(
        run.committed,
        leaf_main(&inputs).expect("and so does the native check")
    );

    let second = case
        .leaf_native(&LeafPruned { export, witness }, &salt)
        .unwrap();
    let request = case.agg_request(&[first, second]);
    let agg = emulate(&elfs.agg, &[request.encode()]).expect("the aggregator ELF accepts");
    let claims: Vec<Claim> = [&first_run, &run]
        .iter()
        .map(|leaf| Claim {
            leaf_id: elfs.leaf_id,
            record_digest: sha256(&leaf.committed),
        })
        .collect();
    assert_eq!(agg.deferred_digest, fold_claims(&claims));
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
        let expected = case
            .single_native()
            .expect("the single run accepts the given proof");
        let single = every_cut_through_the_elfs(&name, &case, &expected, 400).unwrap();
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
