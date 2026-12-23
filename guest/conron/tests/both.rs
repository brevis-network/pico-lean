//! The check of the `both` guest on inductive blocks Lean's kernel refuses and on valid exports,
//! with nothing public (every declaration reaches both checkers, as in
//! `statement/tests/upstream_bugs.rs`) and with a public environment.

use pico_lean_conron::{
    check_export_binary_both, check_export_both, checker_id_both,
    driver::{
        self,
        host::{
            check_records, conron_gated_names, empty_pin_text_decodes_to_the_empty_list, read_both,
            Input, PinList,
        },
        GATED_NAMES,
    },
    Error,
};
use pico_lean_statement::{
    build_witness, check_export, checker_id, encode_export, name_key_of_str,
    pubenv::{build_public_env_with, prune_for_guest},
    DetSet, EnvLeaf, GuestRequest, MembershipProof, PublicEnvTree, PublicStatement, PublicWitness,
    KERNEL_NAMES,
};

fn read(dir: &str, file: &str) -> Vec<u8> {
    std::fs::read(format!("{}/{dir}/{file}", env!("CARGO_MANIFEST_DIR")))
        .unwrap_or_else(|e| panic!("{dir}/{file}: {e}"))
}

fn fixture(file: &str) -> Vec<u8> {
    read("tests/fixtures", file)
}

fn upstream(file: &str) -> Vec<u8> {
    read("../statement/tests/upstream", file)
}

fn request(target: &str, tree: &PublicEnvTree) -> GuestRequest {
    GuestRequest {
        target: target.into(),
        axiom_whitelist: vec![],
        public_env_root: tree.root(),
        verifier_challenge: [0; 32],
    }
}

/// The guest's check with nothing public, on a thread with the guest's 8 MiB stack.
fn both(export: Vec<u8>, target: &str) -> Result<PublicStatement, Error> {
    let tree = PublicEnvTree::new(Vec::new()).unwrap();
    let witness = build_witness(&tree, &export).unwrap();
    let request = request(target, &tree);
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(move || check_export_both(&request, &export, &witness))
        .unwrap()
        .join()
        .unwrap()
}

/// con-ron alone on every record of an export: the message of every refusal. An export it
/// refuses while reading (its record builder checks a block's shape) gives that one message.
fn conron_reasons(export: &[u8]) -> Vec<String> {
    let bin = encode_export(export).unwrap();
    match check_records(Input::Binary(&bin), PinList::Empty) {
        Err(e) => vec![e],
        Ok((_, verdicts)) => verdicts
            .into_iter()
            .filter_map(|v| v.result.err())
            .collect(),
    }
}

/// con-ron's message for a block whose export carries no recursor records. It requires the
/// recursors of every inductive block, so this refusal says nothing about the block's shape.
const NO_RECURSORS: &str = "carries no recursor records";

/// A run's result without the position a read error names: con-ron's parser counts lines, the
/// binary reader records.
fn without_position<T>(r: Result<T, String>) -> Result<T, String> {
    r.map_err(|e| {
        e.rsplit_once(" (")
            .map_or(e.clone(), |(m, _)| m.to_string())
    })
}

/// Inductive blocks that Lean's kernel refuses, with the theorem each export proves: nine of the
/// reproducers in the statement crate's `tests/upstream`, described in its `upstream_bugs.rs`.
/// The default guest refuses them by its staging rule, before nanoda runs. Each export carries
/// the block's recursors, so con-ron's refusal is about the block.
const LEAN_REFUSES: [(&str, &str); 9] = [
    ("ctor_level_imax_95.ndjson", "Evil.t95"),
    ("inductive_inductive_100.ndjson", "Evil.t100"),
    ("ctor_behind_def_101.ndjson", "Evil.t"),
    ("ctor_behind_head_let_101.ndjson", "Evil.t"),
    ("self_nested_behind_def_101.ndjson", "Evil.t"),
    ("self_nested_loop_behind_def_101.ndjson", "Evil.t"),
    ("self_nested_behind_def_as_accepted_101.ndjson", "Evil.t"),
    ("self_nested_through_container_101.ndjson", "Evil.t"),
    ("block_type_without_parameter_in_container.ndjson", "Evil.t"),
];

/// Three more reproducers that Lean's kernel refuses. Their exports carry no recursor records
/// for the block, so con-ron refuses them for that, whatever the block's shape.
const LEAN_REFUSES_WITHOUT_RECURSORS: [(&str, &str); 3] = [
    ("self_nested_101.ndjson", "Evil.t101"),
    ("self_nested_loop_through_container_101.ndjson", "Evil.t"),
    ("self_nested_through_container_mutual_101.ndjson", "Evil.t"),
];

/// Exports Lean accepts, from the same directory.
const LEAN_ACCEPTS: [(&str, &str); 3] = [
    ("ctor_level_ok_95.ndjson", "Evil.t95"),
    ("staged_containers.ndjson", "Staged.c"),
    ("staged_private_inductives.ndjson", "Staged.t"),
];

/// More exports Lean accepts, in this crate's `tests/fixtures`: a hand-built block, and Lean's
/// own exports of `inductive Foo : Type → Type | mk : Box Foo Prop → Foo Prop` (nested through
/// `Box F α | mk : F α → Box F α`) and of `inductive Foo : Arrow | mk : Foo Prop` with
/// `def Arrow := Type → Type`.
const MORE_LEAN_ACCEPTS: [&str; 3] = [
    "valid_block.ndjson",
    "container_valid.ndjson",
    "block_type_behind_def.ndjson",
];

/// con-ron refuses each of the nine blocks for the block itself: it runs before the default
/// guest's check, so these refusals owe nothing to the staging rule or to nanoda.
#[test]
fn conron_refuses_the_blocks_lean_refuses() {
    for (file, target) in LEAN_REFUSES {
        let reasons = conron_reasons(&upstream(file));
        assert!(!reasons.is_empty(), "{file}");
        assert!(
            reasons.iter().all(|r| !r.contains(NO_RECURSORS)),
            "{file}: {reasons:?}"
        );
        match both(upstream(file), target) {
            Err(Error::Conron(_)) => {}
            other => panic!("{file}: expected con-ron to refuse, got {other:?}"),
        }
    }
}

/// The three exports without recursors are refused as well, and for that reason.
#[test]
fn conron_refuses_a_block_without_recursors() {
    for (file, target) in LEAN_REFUSES_WITHOUT_RECURSORS {
        let reasons = conron_reasons(&upstream(file));
        assert!(
            reasons.iter().any(|r| r.contains(NO_RECURSORS)),
            "{file}: {reasons:?}"
        );
        match both(upstream(file), target) {
            Err(Error::Conron(_)) => {}
            other => panic!("{file}: expected con-ron to refuse, got {other:?}"),
        }
    }
}

/// Five of the nine blocks are refused in the default guest by its staging rule alone: the
/// vendored nanoda, run by itself on every declaration, accepts them. con-ron refuses each one
/// for the block itself.
const ONLY_THE_STAGING_RULE: [&str; 5] = [
    "ctor_level_imax_95.ndjson",
    "inductive_inductive_100.ndjson",
    "ctor_behind_def_101.ndjson",
    "ctor_behind_head_let_101.ndjson",
    "block_type_without_parameter_in_container.ndjson",
];

#[test]
fn conron_refuses_what_only_the_staging_rule_refuses() {
    for file in ONLY_THE_STAGING_RULE {
        assert!(LEAN_REFUSES.iter().any(|(f, _)| *f == file), "{file}");
        let export = upstream(file);
        // nanoda alone: `check_declar` panics on a declaration it refuses.
        let parsed = pico_lean_statement::canon::parse_export(&export).unwrap();
        for (_, d) in parsed.declars.iter() {
            parsed.check_declar(d);
        }
        let reasons = conron_reasons(&export);
        assert!(
            !reasons.is_empty() && reasons.iter().all(|r| !r.contains(NO_RECURSORS)),
            "{file}: {reasons:?}"
        );
    }
}

#[test]
fn valid_exports_pass_and_commit_the_both_id() {
    let valid = LEAN_ACCEPTS
        .iter()
        .map(|(file, target)| (*file, upstream(file), *target))
        .chain(
            MORE_LEAN_ACCEPTS
                .iter()
                .map(|file| (*file, fixture(file), "Evil.t")),
        );
    for (file, export, target) in valid {
        assert_eq!(conron_reasons(&export), Vec::<String>::new(), "{file}");
        let statement = both(export, target).unwrap_or_else(|e| panic!("{file}: {e}"));
        assert_eq!(statement.checker_id, checker_id_both());
    }
    assert_ne!(checker_id_both(), checker_id());
}

/// The binary export read by this crate and the NDJSON export read by con-ron's own parser give
/// the same declaration records, field by field and down to the literals and name parts, and so
/// the same verdict for every record.
#[test]
fn the_binary_reader_agrees_with_conrons_parser() {
    let all = LEAN_REFUSES
        .iter()
        .chain(LEAN_REFUSES_WITHOUT_RECURSORS.iter())
        .chain(LEAN_ACCEPTS.iter())
        .map(|(file, _)| (*file, upstream(file)))
        .chain(
            MORE_LEAN_ACCEPTS
                .iter()
                .chain(["quot_public.ndjson", "literals.ndjson"].iter())
                .map(|file| (*file, fixture(file))),
        );
    let mut records = 0;
    for (file, export) in all {
        let bin = encode_export(&export).unwrap();
        let (from_json, from_bin) = read_both(&export, &bin).unwrap();
        records += from_bin.as_ref().map_or(0, |r| r.len());
        assert_eq!(
            without_position(from_bin),
            without_position(from_json),
            "{file}"
        );
        let from_bin = check_records(Input::Binary(&bin), PinList::Empty);
        let from_json = check_records(Input::Ndjson(&export), PinList::Empty);
        assert_eq!(
            without_position(from_bin),
            without_position(from_json),
            "{file}"
        );
    }
    // Most of the exports are read to the end, so the comparison is of records, not of errors.
    assert!(records > 30, "{records}");
}

/// The comparison above is of contents. `literals.ndjson` is Lean's export of a theorem about a
/// `Nat` literal of twenty digits, with a hand-written definition of a string literal appended.
/// The same export with one digit of the `Nat` literal, one letter of the string literal or one
/// letter of a name changed is read as other records.
#[test]
fn a_changed_literal_or_name_part_reads_as_other_records() {
    let export = String::from_utf8(fixture("literals.ndjson")).unwrap();
    let bin = encode_export(export.as_bytes()).unwrap();
    let (from_json, from_bin) = read_both(export.as_bytes(), &bin).unwrap();
    assert_eq!(from_bin, from_json);
    assert_eq!(from_json.unwrap().len(), 8);
    for (from, to) in [
        (
            r#""natVal":"12345678901234567890""#,
            r#""natVal":"12345678901234567891""#,
        ),
        (r#""strVal":"héllo, wörld""#, r#""strVal":"héllo, wòrld""#),
        (r#""str":"Evil""#, r#""str":"Evim""#),
    ] {
        assert_eq!(export.matches(from).count(), 1, "{from}");
        let altered = encode_export(export.replace(from, to).as_bytes()).unwrap();
        let (from_json, from_bin) = read_both(export.as_bytes(), &altered).unwrap();
        assert!(from_json.is_ok() && from_bin.is_ok(), "{from}");
        assert_ne!(from_bin, from_json, "{from}");
    }
}

/// The names whose job reads con-ron's pin list are exactly the ones con-ron's own three lists
/// name, and the statement crate keeps every one of them public. A con-ron whose lists named
/// another name would fail this test. One that read the pin list somewhere else would not, which
/// is why ARCHITECTURE.md ("Changing the guest") asks for the argument to be read again on every
/// new commit.
#[test]
fn the_pin_list_is_read_at_eleven_names_which_are_all_kernel_names() {
    let mut conron = conron_gated_names().unwrap();
    let mut ours: Vec<String> = GATED_NAMES.iter().map(|s| s.to_string()).collect();
    conron.sort();
    ours.sort();
    assert_eq!(conron, ours);
    for name in GATED_NAMES {
        assert!(KERNEL_NAMES.contains(&name), "{name}");
    }
    assert!(empty_pin_text_decodes_to_the_empty_list());
}

#[test]
fn a_witness_that_lists_a_name_twice_is_refused_before_any_check() {
    let export = fixture("valid_block.ndjson");
    let tree = PublicEnvTree::new(Vec::new()).unwrap();
    let full = build_witness(&tree, &export).unwrap();
    let request = request("Evil.t", &tree);

    let mut twice = full.clone();
    twice.private.push(twice.private[0].clone());
    assert!(matches!(
        check_export_both(&request, &export, &twice),
        Err(Error::Witness(m)) if m.contains("duplicate")
    ));

    let mut both_ways = full.clone();
    both_ways
        .public
        .push((both_ways.private[0].0.clone(), dummy_membership()));
    assert!(matches!(
        check_export_both(&request, &export, &both_ways),
        Err(Error::Witness(m)) if m.contains("both public and private")
    ));
}

/// con-ron must check exactly the declarations the witness calls private: a private name left
/// out of the witness, or one the export does not declare, is refused by con-ron's own pass.
#[test]
fn the_private_set_must_match_the_export() {
    let export = fixture("valid_block.ndjson");
    let tree = PublicEnvTree::new(Vec::new()).unwrap();
    let request = request("Evil.t", &tree);
    let full = build_witness(&tree, &export).unwrap();

    let mut missing = full.clone();
    missing.private.pop();
    assert!(matches!(
        check_export_both(&request, &export, &missing),
        Err(Error::Conron(m)) if m.contains("does not list")
    ));

    let mut extra = full.clone();
    let mut key = extra.private[0].0.clone();
    *key.last_mut().unwrap() ^= 1;
    extra.private.push((key, extra.private[0].1.clone()));
    assert!(matches!(
        check_export_both(&request, &export, &extra),
        Err(Error::Conron(m)) if m.contains("does not declare")
    ));
}

/// The statement's checker id names the con-ron commit, and `Cargo.toml` pins the dependency to
/// a commit: they are the same one.
#[test]
fn the_checker_id_names_the_pinned_conron_commit() {
    let manifest = include_str!("../Cargo.toml");
    let pin = format!(r#"rev = "{}""#, pico_lean_conron::CONRON_COMMIT);
    assert_eq!(manifest.matches(&pin).count(), 1, "{pin}");
    assert_eq!(manifest.matches("rev = ").count(), 1);
}

fn dummy_membership() -> MembershipProof {
    MembershipProof {
        index: 0,
        siblings: vec![[0; 32]],
    }
}

/// A block claimed public is not checked by con-ron: its job is skipped. The claim itself is
/// checked by the default guest's check, which refuses a public entry without a Merkle proof.
/// So a block con-ron would refuse cannot be hidden from it by calling it public.
#[test]
fn a_false_public_claim_is_refused_by_the_default_check() {
    let file = "inductive_inductive_100.ndjson";
    let export = upstream(file);
    let tree = PublicEnvTree::new(Vec::new()).unwrap();
    let request = request("Evil.t100", &tree);
    let honest = build_witness(&tree, &export).unwrap();
    assert!(matches!(
        check_export_both(&request, &export, &honest),
        Err(Error::Conron(_))
    ));

    // The same export with the block's six names moved to the public list.
    let block: Vec<Vec<u8>> = ["T", "U", "T.mk", "U.mk", "T.rec", "U.rec"]
        .iter()
        .map(|n| name_key_of_str(n))
        .collect();
    let mut claimed = honest.clone();
    claimed.private.retain(|(k, _)| !block.contains(k));
    assert_eq!(claimed.private.len(), honest.private.len() - block.len());
    claimed
        .public
        .extend(block.into_iter().map(|k| (k, dummy_membership())));
    match check_export_both(&request, &export, &claimed) {
        Err(Error::Statement(pico_lean_statement::Error::Witness(_))) => {}
        other => panic!("expected the witness check to refuse, got {other:?}"),
    }
}

/// An export pruned against a public environment that holds every declaration but the target,
/// with its witness.
fn pruned(export: &[u8], target: &str) -> (PublicEnvTree, GuestRequest, Vec<u8>, PublicWitness) {
    let env = build_public_env_with(export, None, false).unwrap();
    let leaves: Vec<EnvLeaf> = env
        .tree
        .leaves()
        .iter()
        .filter(|l| l.name != target)
        .cloned()
        .collect();
    let tree = PublicEnvTree::new(leaves).unwrap();
    let pruned = prune_for_guest(export, &tree).unwrap();
    let request = GuestRequest {
        target: target.into(),
        axiom_whitelist: env.whitelist,
        public_env_root: tree.root(),
        verifier_challenge: [0; 32],
    };
    (tree, request, pruned.export, pruned.witness)
}

/// The jobs con-ron runs on a binary export, given the witness.
fn jobs(bin: &[u8], witness: &PublicWitness) -> Result<driver::Outcome, String> {
    let public: DetSet<&[u8]> = witness.public.iter().map(|(k, _)| k.as_slice()).collect();
    let private: DetSet<&[u8]> = witness.private.iter().map(|(k, _)| k.as_slice()).collect();
    driver::check_private(bin, &public, &private)
}

/// With a public environment, con-ron runs the job of the private record only: the public
/// records enter its index unchecked.
#[test]
fn public_records_are_indexed_and_only_the_private_one_is_checked() {
    let (_, request, export, witness) = pruned(&fixture("valid_block.ndjson"), "Evil.t");
    assert_eq!(witness.private.len(), 1);
    assert!(!witness.public.is_empty());
    let statement = check_export_both(&request, &export, &witness).unwrap();
    assert_eq!(statement.checker_id, checker_id_both());

    let bin = encode_export(&export).unwrap();
    let outcome = jobs(&bin, &witness).unwrap();
    assert_eq!(outcome.checked, 1);
    assert!(outcome.file_records > 1);
}

/// A `Quot` record says which quotient constant it is (`kind`). nanoda does not read the field
/// and the public-environment digest does not cover it, but con-ron installs the constant of
/// that kind. So con-ron's job is run for every `Quot` record, public ones included: it holds
/// the record to con-ron's own quotient at that kind. The theorem here uses `Quot.mk` and
/// `Quot.sound` and not `Quot.lift`, so an export whose `Quot.lift` record claims another kind
/// is refused only because that record's own job runs.
#[test]
fn a_public_quot_record_is_held_to_its_kind() {
    // Lean's own export of a theorem proved with `Quot.sound`.
    let (_, request, export, witness) = pruned(&fixture("quot_public.ndjson"), "Evil.t");
    assert_eq!(witness.private.len(), 1);
    check_export_both(&request, &export, &witness).unwrap();

    let honest = String::from_utf8(export.clone()).unwrap();
    assert_eq!(honest.matches(r#""kind":"lift""#).count(), 1);
    let altered = honest
        .replace(r#""kind":"lift""#, r#""kind":"ind""#)
        .into_bytes();
    // The default guest's check sees no difference.
    check_export(&request, &altered, &witness).unwrap();
    let bin = encode_export(&altered).unwrap();
    match check_export_binary_both(&request, &bin, &witness) {
        Err(Error::Conron(m)) => assert!(m.contains("quot"), "{m}"),
        other => panic!("expected con-ron to refuse, got {other:?}"),
    }

    // In the honest export, the private theorem and the four `Quot` records get a job.
    let bin = encode_export(&export).unwrap();
    assert_eq!(jobs(&bin, &witness).unwrap().checked, 5);
}
