//! The rules of one leaf, against exports and witnesses a dishonest host would write.

mod common;
use std::collections::HashSet;

use common::*;
use pico_lean_statement::{
    aggregate, build_leaf_witness, name_key_of_str,
    pubenv::{prune_for_leaf, LeafPruned},
    AggRequest, Error, GuestRequest, LeafChecked, LeafOptions, LeafWitness, MembershipProof,
};
use serde_json::json;

fn chain() -> Case {
    Case::new(&fixture("Chain"), &["Priv"], "Priv.target")
}

/// The honest witness for an edited leaf export, with the names `like` assumed still assumed.
fn rewitness(case: &Case, export: &[u8], like: &LeafWitness) -> LeafWitness {
    let assumed: HashSet<Vec<u8>> = like.assumed.iter().cloned().collect();
    build_leaf_witness(&case.tree, export, &assumed).unwrap()
}

/// The leaf of `case` that establishes the private units `from..to`.
fn leaf_over(case: &Case, from: usize, to: usize) -> LeafPruned {
    prune_for_leaf(&case.pruned.export, &case.tree, from..to).unwrap()
}

/// `leaf` with its export edited, and the witness rebuilt for the edited export.
fn edited(case: &Case, leaf: &LeafPruned, edit: impl FnOnce(&mut Records)) -> LeafPruned {
    let mut records = Records::parse(&leaf.export);
    edit(&mut records);
    let export = records.bytes();
    LeafPruned {
        witness: rewitness(case, &export, &leaf.witness),
        export,
    }
}

fn run_with(case: &Case, leaf: &LeafPruned, witness: &LeafWitness) -> Result<LeafChecked, Refusal> {
    run_leaf(
        &LeafOptions::default(),
        &case.request,
        &leaf.export,
        witness,
        0,
    )
}

fn aggregate_leaves(case: &Case, leaves: &[LeafChecked]) -> Result<Vec<u8>, Error> {
    let request = AggRequest::from_leaves(0, &case.request, leaves);
    let a = aggregate(&programs(), &request)?;
    assert!(oracle_accepts(&a.claims, leaves));
    Ok(a.statement.encode())
}

fn witness_error(r: Result<LeafChecked, Refusal>, why: &str) {
    match r {
        Err(Refusal::Error(Error::Witness(m))) => assert!(m.contains(why), "{m}, expected {why}"),
        other => panic!("expected a witness error ({why}), got {other:?}"),
    }
}

fn policy_error(r: Result<LeafChecked, Refusal>, why: &str) {
    match r {
        Err(Refusal::Error(Error::Policy(m))) => assert!(m.contains(why), "{m}, expected {why}"),
        other => panic!("expected a policy error ({why}), got {other:?}"),
    }
}

fn key(name: &str) -> Vec<u8> {
    name_key_of_str(name)
}

/// An assumed theorem is an axiom of its type: the proof body in its record, which no digest
/// covers, is never used. (That the forged body does prove the false theorem when it is
/// unfolded, so that this test cannot pass for a fixture that lost it, is held by
/// `the_forged_body_proves_the_false_theorem_when_it_is_unfolded` in `split_coverage.rs`.) A second leaf is handed the declarations an honest first leaf
/// established, with another proof body for `reach_zero`, and a proof of the false
/// `Same one two` that checks only if that body is unfolded.
#[test]
fn an_assumed_theorem_never_lends_its_proof_body() {
    // One public environment for both: the library of the forged export, which holds the
    // honest one's.
    let case = |export: &str| {
        let (tree, whitelist) = library(&fixture("Forged"), &["Priv"]);
        Case::with_tree(&fixture(export), tree, whitelist, "Priv.target")
    };
    let (honest, forged) = (case("Unfold"), case("Forged"));
    assert_eq!(honest.tree.root(), forged.tree.root());

    // Leaf 1, honest: the block `Reach`, `depth`, `reach_zero` and `depth_zero`.
    // Its proof of `depth_zero` unfolds the proof of `reach_zero`, so it is run by a leaf
    // program that does not seal. What matters below is the second leaf.
    let first = honest
        .leaf_with(&unsealed(), &honest.leaves(&[4])[0], 1)
        .unwrap();

    // Leaf 2 as the forger writes it: the same four units assumed, every record with the body
    // the forger chose, and `keep` established.
    let second = |keep: &[&str]| {
        let mut records = Records::parse(&forged.pruned.export);
        for name in ["Priv.bad", "Priv.target", "Priv.harmless"] {
            if !keep.contains(&name) {
                records.remove(name);
            }
        }
        let export = records.bytes();
        let assumed: HashSet<Vec<u8>> = first.established.iter().map(|e| e.key.clone()).collect();
        let witness = build_leaf_witness(&forged.tree, &export, &assumed).unwrap();
        LeafPruned { export, witness }
    };

    // The harmless twin: a body nothing depends on changes nothing. The leaf is accepted, its
    // assumed entries are exactly what the honest leaf established (the forged body is in no
    // digest), and the pair aggregates.
    let twin = second(&["Priv.harmless"]);
    let request = GuestRequest {
        target: "Priv.harmless".into(),
        ..forged.request.clone()
    };
    let options = LeafOptions::default();
    let checked = run_leaf(&options, &request, &twin.export, &twin.witness, 2)
        .expect("a junk proof body of an assumed theorem must not matter");
    assert_eq!(checked.assumed.len(), first.established.len());
    for e in &checked.assumed {
        assert!(first.established.contains(e));
    }
    let agg = AggRequest::from_leaves(0, &request, &[first.clone(), checked]);
    aggregate(&programs(), &agg).unwrap();

    // The attack: `bad` and the false `target`. Refused inside the checker, because
    // `reach_zero` is an axiom here and `depth N.zero reach_zero` does not reduce (the
    // message is the checker's own: a failed definitional equality).
    let attack = second(&["Priv.bad", "Priv.target"]);
    match forged.leaf(&attack, 2) {
        // The checker's own refusal and no other panic: a broken fixture or an index out of
        // range would be one too.
        Err(Refusal::Panic(message)) => assert!(
            message.contains("assertion failed: ok"),
            "refused, but not by the failed definitional equality: {message}"
        ),
        Ok(leaf) => {
            let statement = aggregate_leaves(&forged, &[first, leaf]);
            panic!(
                "a false theorem was accepted; aggregated: {}",
                statement.is_ok()
            )
        }
        other => panic!("{other:?}"),
    }
}

/// Every established declaration is checked: a wrong proof at each position in turn is refused,
/// with sealing off and on, in one leaf and in the second of two.
#[test]
fn a_wrong_proof_at_any_established_position_is_refused() {
    let case = chain();
    let theorems = [
        "Priv.add_zero",
        "Priv.posOne._proof_1",
        "Priv.Pair.swap_swap",
        "Priv.ev_two",
        "Priv.uses_all",
        "Priv.double_zero",
        "Priv.target",
    ];
    let whole = leaf_over(&case, 0, case.units.len());
    let second = leaf_over(&case, 11, case.units.len());
    for seal in [false, true] {
        let options = LeafOptions {
            seal_checked_theorems: seal,
            ..Default::default()
        };
        let run = |l: &LeafPruned| run_leaf(&options, &case.request, &l.export, &l.witness, 0);
        run(&whole).unwrap();
        run(&second).unwrap();
        for name in theorems {
            for leaf in [&whole, &second] {
                // The theorem's own type in place of its proof.
                let bad = edited(&case, leaf, |r| {
                    let d = r.decl(name);
                    d["value"] = d["type"].clone();
                });
                assert!(
                    matches!(run(&bad), Err(Refusal::Panic(_))),
                    "{name}, sealing {seal}"
                );
            }
        }
        // A definition with a value of another type, first of all established declarations.
        let bad = edited(&case, &whole, |r| {
            let add = r.decl("Lib.N.add")["value"].clone();
            r.decl("Priv.double")["value"] = add;
        });
        assert!(
            matches!(run(&bad), Err(Refusal::Panic(_))),
            "sealing {seal}"
        );
    }
}

/// Each class claimed for a unit of each other class. Refused by the leaf where the claim needs
/// a proof it cannot have, and by the aggregator where the leaf has nothing to hold it to.
#[test]
fn a_unit_claimed_in_another_class_is_refused() {
    let case = chain();
    let first = case.leaf(&leaf_over(&case, 0, 11), 1).unwrap();
    let second = leaf_over(&case, 11, case.units.len());
    let honest = case.leaf(&second, 2).unwrap();
    aggregate_leaves(&case, &[first.clone(), honest]).unwrap();
    let w = &second.witness;
    let borrowed_path: MembershipProof = w.public[0].1.clone();
    let absent = w.established[0].1.clone();
    let run = |witness: LeafWitness| run_with(&case, &second, &witness);
    fn take<P>(list: &mut Vec<(Vec<u8>, P)>, name: &str) {
        let at = list.iter().position(|(k, _)| *k == key(name)).unwrap();
        list.remove(at);
    }

    // Public as assumed: the leaf has no proof to ask for; the aggregator finds no leaf that
    // established the name.
    let mut x = w.clone();
    take(&mut x.public, "Lib.one");
    x.assumed.push(key("Lib.one"));
    let leaf = run(x).unwrap();
    let err = aggregate_leaves(&case, &[first.clone(), leaf]).unwrap_err();
    assert!(
        err.to_string().contains("no earlier leaf established"),
        "{err}"
    );

    // Public as established: there is no proof that a name of the tree is absent from it.
    let mut x = w.clone();
    take(&mut x.public, "Lib.one");
    x.established.push((key("Lib.one"), absent.clone()));
    witness_error(run(x), "is in the public environment");

    // Assumed as public: no membership proof.
    let mut x = w.clone();
    x.assumed.retain(|k| *k != key("Priv.double"));
    x.public.push((key("Priv.double"), borrowed_path.clone()));
    witness_error(run(x), "not a loadable public unit");

    // Assumed as established: the leaf checks the definition again and establishes it a
    // second time, which the aggregator refuses.
    let mut x = w.clone();
    x.assumed.retain(|k| *k != key("Priv.double"));
    let proof = case.tree.non_membership(&key("Priv.double")).unwrap();
    x.established.push((key("Priv.double"), proof));
    let leaf = run(x).unwrap();
    let err = aggregate_leaves(&case, &[first.clone(), leaf]).unwrap_err();
    assert!(err.to_string().contains("established twice"), "{err}");

    // Established as public: no membership proof.
    let mut x = w.clone();
    take(&mut x.established, "Priv.target");
    x.public.push((key("Priv.target"), borrowed_path));
    witness_error(run(x), "not a loadable public unit");

    // Established as assumed: the leaf accepts the theorem without checking it; the
    // aggregator finds no leaf that established it.
    let mut x = w.clone();
    take(&mut x.established, "Priv.uses_all");
    x.assumed.push(key("Priv.uses_all"));
    let leaf = run(x).unwrap();
    assert!(leaf.assumed.iter().any(|e| e.key == key("Priv.uses_all")));
    assert!(leaf
        .established
        .iter()
        .all(|e| e.key != key("Priv.uses_all")));
    let err = aggregate_leaves(&case, &[first.clone(), leaf]).unwrap_err();
    assert!(
        err.to_string().contains("no earlier leaf established"),
        "{err}"
    );

    // An assumed theorem claimed established: its record holds a placeholder, not a proof.
    let third = leaf_over(&case, 12, case.units.len());
    let mut x = third.witness.clone();
    assert!(x.assumed.contains(&key("Priv.add_zero")));
    x.assumed.retain(|k| *k != key("Priv.add_zero"));
    let proof = case.tree.non_membership(&key("Priv.add_zero")).unwrap();
    x.established.push((key("Priv.add_zero"), proof));
    let r = run_with(&case, &third, &x);
    assert!(matches!(r, Err(Refusal::Panic(_))), "{r:?}");
}

/// The witness rules: one entry per declaration name over the three lists, all members of a
/// unit in one list, no unused entry, and no class by default.
#[test]
fn the_witness_names_every_declaration_once() {
    let case = chain();
    // Establishes the blocks `Box`, `Rose` and `Pair` among others; assumes `double`.
    let leaf = leaf_over(&case, 1, 18);
    let w = &leaf.witness;
    assert!(w.assumed.contains(&key("Priv.double")));
    let run = |witness: LeafWitness| run_with(&case, &leaf, &witness);
    run(w.clone()).unwrap();
    let est = |name: &str| {
        let at = w.established.iter().position(|(k, _)| *k == key(name));
        w.established[at.unwrap()].clone()
    };

    // No entry at all, for a declaration of each class: refused, never taken for a class.
    let mut x = w.clone();
    x.established.retain(|(k, _)| *k != key("Priv.Pair.swap"));
    witness_error(run(x), "missing witness entry");
    let mut x = w.clone();
    x.assumed.retain(|k| *k != key("Priv.double"));
    witness_error(run(x), "missing witness entry");
    let mut x = w.clone();
    x.public.remove(0);
    witness_error(run(x), "missing witness entry");

    // A name in two lists.
    let mut x = w.clone();
    x.assumed.push(key("Priv.Pair.swap"));
    witness_error(run(x), "unused witness entries");
    let mut x = w.clone();
    x.established
        .push((key("Priv.double"), est("Priv.Pair.swap").1));
    witness_error(run(x), "unused witness entries");
    let mut x = w.clone();
    x.assumed.push(w.public[0].0.clone());
    witness_error(run(x), "unused witness entries");

    // A name twice in one list.
    let mut x = w.clone();
    x.assumed.push(key("Priv.double"));
    witness_error(run(x), "duplicate assumed entry");
    let mut x = w.clone();
    x.established.push(est("Priv.Pair.swap"));
    witness_error(run(x), "duplicate established entry");
    let mut x = w.clone();
    x.public.push(w.public[0].clone());
    witness_error(run(x), "duplicate public entry");

    // An entry for a name the export does not hold.
    let mut x = w.clone();
    x.assumed.push(key("Priv.nowhere"));
    witness_error(run(x), "unused witness entries");
    let mut x = w.clone();
    x.established
        .push((key("Priv.nowhere"), est("Priv.Pair.swap").1));
    witness_error(run(x), "unused witness entries");

    // A block cut across classes: its type established and a constructor or recursor assumed;
    // its type assumed and other members established; a public block with a member assumed.
    for member in ["Priv.Rose.node", "Priv.Rose.rec_1"] {
        let mut x = w.clone();
        x.established.retain(|(k, _)| *k != key(member));
        x.assumed.push(key(member));
        witness_error(run(x), "missing witness entry");
    }
    let mut x = w.clone();
    x.established.retain(|(k, _)| *k != key("Priv.Rose"));
    x.assumed.push(key("Priv.Rose"));
    witness_error(run(x), "unit is partly assumed");
    let mut x = w.clone();
    x.public.retain(|(k, _)| *k != key("Lib.N.succ"));
    x.assumed.push(key("Lib.N.succ"));
    witness_error(run(x), "unit is partly public");
}

/// Two declarations with one name in a leaf's export: refused before any rule, as today.
#[test]
fn a_name_twice_in_one_export_is_refused() {
    let case = chain();
    let leaf = leaf_over(&case, 0, 8);
    let mut records = Records::parse(&leaf.export);
    let at = records.line_of("Priv.double");
    let twice = records.lines[at].clone();
    records.lines.insert(at + 1, twice);
    let twice = LeafPruned {
        export: records.bytes(),
        witness: leaf.witness.clone(),
    };
    let r = run_with(&case, &twice, &leaf.witness);
    assert!(r.is_err(), "{r:?}");
}

/// A private axiom, a private `Quot` record and a private declaration under a name the kernel
/// treats specially are refused whether the leaf establishes them or assumes them.
#[test]
fn axioms_quot_and_kernel_names_come_from_the_public_environment_only() {
    let case = chain();
    let first = leaf_over(&case, 0, 11);
    let second = leaf_over(&case, 11, case.units.len());
    assert!(second.witness.assumed.contains(&key("Priv.double")));
    assert!(second.witness.assumed.contains(&key("Priv.secret")));
    let as_axiom = |r: &mut Records| {
        let d = r.decl("Priv.double").clone();
        let body = json!({"name": d["name"], "levelParams": d["levelParams"],
            "type": d["type"], "isUnsafe": false});
        r.retag("Priv.double", "axiom", body);
    };
    let as_quot = |r: &mut Records| {
        let d = r.decl("Priv.double").clone();
        let body = json!({"name": d["name"], "levelParams": d["levelParams"],
            "type": d["type"], "kind": "type"});
        r.retag("Priv.double", "quot", body);
    };
    for (established, leaf) in [(true, &first), (false, &second)] {
        case.leaf(leaf, 0).unwrap();
        policy_error(
            case.leaf(&edited(&case, leaf, as_axiom), 0),
            "private axiom",
        );
        policy_error(
            case.leaf(&edited(&case, leaf, as_quot), 0),
            "private Quot declaration",
        );
        // `Priv.secret` renamed to `Nat`, in the class it had.
        let mut records = Records::parse(&leaf.export);
        records.rename_to_root("Priv.secret", "Nat");
        let export = records.bytes();
        let mut assumed: HashSet<Vec<u8>> = leaf.witness.assumed.iter().cloned().collect();
        if !established {
            assumed.insert(key("Nat"));
        }
        let witness = build_leaf_witness(&case.tree, &export, &assumed).unwrap();
        assert_eq!(witness.assumed.contains(&key("Nat")), !established);
        policy_error(
            case.leaf(&LeafPruned { export, witness }, 0),
            "kernel-special name",
        );
    }
}

/// The target: reported only by the leaf that establishes it, as a theorem, with its place in
/// the established list; a leaf that assumes it, loads it as public or does not hold it reports
/// nothing.
#[test]
fn only_the_leaf_that_establishes_the_target_reports_it() {
    let case = chain();
    let n = case.units.len();
    let with_target = |target: &str| GuestRequest {
        target: target.into(),
        ..case.request.clone()
    };
    let options = LeafOptions::default();
    let run = |leaf: &LeafPruned, target: &str| {
        run_leaf(
            &options,
            &with_target(target),
            &leaf.export,
            &leaf.witness,
            0,
        )
    };
    let first = leaf_over(&case, 0, n - 1);
    let last = leaf_over(&case, n - 1, n);
    assert!(last.witness.assumed.contains(&key("Priv.double_zero")));

    // Established: reported, with the index of its entry.
    for (leaf, target) in [
        (&last, "Priv.target"),
        (&first, "Priv.double_zero"),
        (&first, "Priv.add_zero"),
    ] {
        let checked = run(leaf, target).unwrap();
        let report = checked
            .record
            .target
            .expect("the leaf establishes the target");
        assert_eq!(checked.established[report.index as usize].key, key(target));
    }
    // Assumed, public, absent: no report, and the leaf is accepted.
    for target in ["Priv.double_zero", "Lib.Same.trans", "No.such.name", ""] {
        let checked = run(&last, target).unwrap();
        assert_eq!(checked.record.target, None, "{target}");
    }
    assert_eq!(run(&first, "Priv.target").unwrap().record.target, None);
    // Established, but not a theorem: refused.
    for target in ["Priv.double", "Priv.Pair", "Priv.Pair.mk", "Priv.secret"] {
        policy_error(run(&first, target), "target must be a private theorem");
    }

    // A split whose leaves were all given a target that only the first one establishes: one
    // report, and the aggregator commits that theorem's statement.
    let leaves = [
        run(&first, "Priv.double_zero").unwrap(),
        run(&last, "Priv.double_zero").unwrap(),
    ];
    let request = AggRequest::from_leaves(0, &with_target("Priv.double_zero"), &leaves);
    let a = aggregate(&programs(), &request).unwrap();
    assert_eq!(a.statement.target, "Priv.double_zero");
    // A public theorem as the target: no leaf reports it.
    let leaves = [
        run(&first, "Lib.Same.trans").unwrap(),
        run(&last, "Lib.Same.trans").unwrap(),
    ];
    let request = AggRequest::from_leaves(0, &with_target("Lib.Same.trans"), &leaves);
    assert!(aggregate(&programs(), &request).is_err());
}

/// The reporting leaf computes the statement digest from bound data only: a unit the target's
/// type reaches that the leaf was not given is a refusal, not an omission.
#[test]
fn the_statement_digest_needs_every_unit_the_target_reaches() {
    let case = chain();
    let n = case.units.len();
    let last = leaf_over(&case, n - 1, n);
    case.leaf(&last, 0).unwrap();
    // `target : Same (double one) two`; `double` unfolds to `N.add`.
    for missing in ["Priv.double", "Lib.N.add", "Lib.one", "Lib.two"] {
        let cut = edited(&case, &last, |r| r.remove(missing));
        match case.leaf(&cut, 0) {
            Err(Refusal::Error(Error::Encoding(m))) => {
                assert!(
                    m.contains("statement closure refers to a missing constant"),
                    "{missing}: {m}"
                )
            }
            other => panic!("{missing}: {other:?}"),
        }
    }
}

/// A leaf refuses an export in which it establishes nothing.
#[test]
fn a_leaf_that_establishes_nothing_is_refused() {
    let case = chain();
    let leaf = leaf_over(&case, 0, 1);
    let mut w = leaf.witness.clone();
    let (k, _) = w.established.pop().unwrap();
    assert!(w.established.is_empty());
    w.assumed.push(k);
    policy_error(run_with(&case, &leaf, &w), "establishes nothing");
}

/// The staging rule for private inductive blocks holds across a cut: each block that the
/// unsplit guest refuses is refused by the leaf that establishes it, wherever the cut is, with
/// its containers and definitions in an earlier leaf or in the same one.
#[test]
fn a_block_not_in_staged_form_is_refused_by_the_leaf_that_establishes_it() {
    let reproducers = [
        ("inductive_inductive_100", "Evil.t100"),
        ("ctor_level_imax_95", "Evil.t95"),
        ("self_nested_101", "Evil.t101"),
        ("ctor_behind_def_101", "Evil.t"),
        ("ctor_behind_head_let_101", "Evil.t"),
        ("self_nested_behind_def_101", "Evil.t"),
        ("self_nested_loop_behind_def_101", "Evil.t"),
        ("self_nested_behind_def_as_accepted_101", "Evil.t"),
        ("self_nested_through_container_101", "Evil.t"),
        ("self_nested_loop_through_container_101", "Evil.t"),
        ("self_nested_through_container_mutual_101", "Evil.t"),
        ("block_type_without_parameter_in_container", "Evil.t"),
    ];
    let mut in_a_later_leaf = 0;
    for (file, target) in reproducers {
        let export = std::fs::read(fixture_path("upstream", &format!("{file}.ndjson"))).unwrap();
        // Some of these files are written by hand; the host's pruner reads the exporter's
        // compact form.
        let export = Records::parse(&export).bytes();
        // Every declaration is private: the public environment is empty.
        let tree = pico_lean_statement::PublicEnvTree::new(Vec::new()).unwrap();
        let case = Case::with_tree(&export, tree, Vec::new(), target);
        let n = case.units.len();
        let mut cuts: Vec<Vec<usize>> = vec![vec![]];
        cuts.extend((1..n).map(|c| vec![c]));
        for c in cuts {
            match case.split(&c) {
                Err((Some(leaf), Refusal::Error(Error::Policy(m)))) => {
                    assert!(m.contains("staged form"), "{file}, cuts {c:?}: {m}");
                    in_a_later_leaf += (leaf > 0) as usize;
                }
                Ok(_) => panic!("{file}, cuts {c:?}: accepted"),
                Err(other) => panic!("{file}, cuts {c:?}: {other:?}"),
            }
        }
    }
    // In some of these the refused block is in the second leaf, after its containers.
    assert!(in_a_later_leaf >= 8, "{in_a_later_leaf}");
}

/// An assumed definition that mentions a block the same leaf establishes: the leaf has nothing
/// to refuse it with, and the walk refuses it whatever else is tried.
#[test]
fn an_assumed_declaration_cannot_name_a_block_established_later() {
    let case = chain();
    // `Pair` with its projections and `Pair.swap`, which mentions the block.
    let (from, to) = (
        case.unit_of("Priv.Pair"),
        case.unit_of("Priv.Pair.swap") + 1,
    );
    let honest = leaf_over(&case, from, to);
    let before = case.leaf(&leaf_over(&case, 0, from), 0).unwrap();
    // The block established, everything that mentions it assumed.
    let mut w = honest.witness.clone();
    for name in ["Priv.Pair.snd", "Priv.Pair.fst", "Priv.Pair.swap"] {
        w.established.retain(|(k, _)| *k != key(name));
        w.assumed.push(key(name));
    }
    let leaf = run_with(&case, &honest, &w).unwrap();
    assert!(leaf.assumed.iter().any(|e| e.key == key("Priv.Pair.swap")));
    let request = GuestRequest {
        target: "Priv.Pair.swap".into(),
        ..case.request.clone()
    };
    let agg = |leaves: &[LeafChecked]| {
        aggregate(&programs(), &AggRequest::from_leaves(0, &request, leaves))
    };
    let err = agg(&[before.clone(), leaf.clone()]).unwrap_err();
    assert!(
        err.to_string().contains("no earlier leaf established"),
        "{err}"
    );
    // An earlier leaf that establishes `Pair.swap` must hold the block too, and then the block
    // is established twice.
    let earlier = case.leaf(&honest, 2).unwrap();
    let err = agg(&[before, earlier, leaf]).unwrap_err();
    assert!(err.to_string().contains("established twice"), "{err}");
}

/// A declaration that mentions a name its leaf was not given is refused by the leaf: in a
/// definition's value, a theorem's type, a constructor's type and a theorem's proof.
#[test]
fn a_declaration_that_mentions_an_undeclared_name_is_refused() {
    let case = chain();
    let cases = [
        // (the unit the leaf establishes, the declaration left out)
        ("Priv.double", "Lib.N.add"),
        ("Priv.ev_two", "Lib.two"),
        ("Priv.Rose", "Priv.Box"),
        ("Priv.Pos", "Lib.N.add"),
        ("Priv.Pair.swap_swap", "Priv.Pair.swap"),
    ];
    for (unit, missing) in cases {
        let u = case.unit_of(unit);
        let honest = leaf_over(&case, u, u + 1);
        case.leaf(&honest, 0)
            .unwrap_or_else(|e| panic!("{unit}: {e:?}"));
        let cut = edited(&case, &honest, |r| r.remove(missing));
        let r = case.leaf(&cut, 0);
        assert!(r.is_err(), "{unit} without {missing}: accepted");
    }
}

/// The two lists are what the leaf did: one entry per declaration name, each with the digest of
/// its unit, the established ones in checked order; and they equal a recomputation from the
/// export that knows nothing of the leaf.
#[test]
fn the_lists_are_the_declarations_and_their_unit_digests() {
    use pico_lean_statement::canon::{parse_export, Analysis};
    let case = chain();
    let a = Analysis::new(&parse_export(&case.pruned.export).unwrap()).unwrap();
    let private: HashSet<Vec<u8>> = case
        .pruned
        .witness
        .private
        .iter()
        .map(|(k, _)| k.clone())
        .collect();
    // Every private declaration of the guest export, in export order.
    let expected: Vec<(Vec<u8>, [u8; 32])> = (0..a.keys.len())
        .filter(|&i| private.contains(&a.keys[i]))
        .map(|i| (a.keys[i].clone(), a.unit_digest(i)))
        .collect();
    let names: usize = case.units.iter().map(|u| u.len()).sum();
    assert_eq!(expected.len(), names);

    for cuts in [
        vec![],
        vec![5],
        vec![3, 9, 14],
        (1..case.units.len()).collect(),
    ] {
        let split = case.split(&cuts).unwrap();
        let established: Vec<(Vec<u8>, [u8; 32])> = split
            .leaves
            .iter()
            .flat_map(|l| l.established.iter().map(|e| (e.key.clone(), e.digest)))
            .collect();
        assert_eq!(established, expected, "cuts {cuts:?}");
        // Whatever a leaf assumed is an entry an earlier leaf established, and its assumed list
        // names every declaration its witness called assumed, once.
        let inputs = case.leaves(&cuts);
        for (j, leaf) in split.leaves.iter().enumerate() {
            for e in &leaf.assumed {
                assert!(split.leaves[..j].iter().any(|l| l.established.contains(e)));
            }
            let listed: HashSet<&Vec<u8>> = leaf.assumed.iter().map(|e| &e.key).collect();
            let claimed: HashSet<&Vec<u8>> = inputs[j].witness.assumed.iter().collect();
            assert_eq!(listed, claimed, "cuts {cuts:?}, leaf {j}");
            assert_eq!(leaf.assumed.len(), claimed.len());
        }
    }
    // The members of a block each have an entry, all with the block's digest.
    let whole = case.split(&[]).unwrap();
    let digest_of = |name: &str| {
        let e = whole.leaves[0]
            .established
            .iter()
            .find(|e| e.key == key(name));
        e.unwrap_or_else(|| panic!("no entry for {name}")).digest
    };
    let rose = [
        "Priv.Rose",
        "Priv.Rose.node",
        "Priv.Rose.rec",
        "Priv.Rose.rec_1",
    ];
    let ev = [
        "Priv.Ev",
        "Priv.Od",
        "Priv.Ev.zero",
        "Priv.Ev.succ",
        "Priv.Od.succ",
        "Priv.Od.rec",
        "Priv.Ev.rec",
    ];
    for member in rose {
        assert_eq!(digest_of(member), digest_of("Priv.Rose"), "{member}");
    }
    for member in ev {
        assert_eq!(digest_of(member), digest_of("Priv.Ev"), "{member}");
    }
    assert_ne!(digest_of("Priv.Rose"), digest_of("Priv.Ev"));
}

/// An assumed declaration whose copy in a later leaf differs from what was established, in one
/// field. Five of the nine are accepted by the leaf with another unit digest in its assumed
/// list, which the aggregator refuses. The other four never reach the digest: this leaf's own
/// proofs use the declaration, and the checker refuses them against the altered copy. That the
/// digest binds those fields too is held by `every_field_of_an_assumed_copy_is_bound`
/// (`split_coverage.rs`), with a leaf that needs none of what it assumes.
#[test]
fn an_altered_copy_of_an_assumed_declaration_is_refused() {
    let case = chain();
    let first = case.leaf(&leaf_over(&case, 0, 12), 1).unwrap();
    let second = leaf_over(&case, 12, case.units.len());
    assert!(second.witness.assumed.contains(&key("Priv.add_zero")));
    type Edit = Box<dyn Fn(&mut Records)>;
    let edits: Vec<(&str, Edit)> = vec![
        (
            "a definition's value",
            Box::new(|r| {
                let v = r.decl("Lib.N.add")["value"].clone();
                r.decl("Priv.double")["value"] = v;
            }),
        ),
        (
            "an opaque constant's value",
            Box::new(|r| {
                let v = r.decl("Lib.two")["value"].clone();
                r.decl("Priv.secret")["value"] = v;
            }),
        ),
        (
            "a definition's reducibility hint",
            Box::new(|r| r.decl("Priv.Pair.swap")["hints"] = json!("abbrev")),
        ),
        (
            "a theorem's type",
            Box::new(|r| {
                let t = r.decl("Lib.Same.trans")["type"].clone();
                r.decl("Priv.add_zero")["type"] = t;
            }),
        ),
        (
            "an opaque constant presented as a definition",
            Box::new(|r| {
                let d = r.decl("Priv.secret").clone();
                let body = json!({"name": d["name"], "levelParams": d["levelParams"],
                    "type": d["type"], "value": d["value"], "hints": "opaque",
                    "safety": "safe", "all": [d["name"]]});
                r.retag("Priv.secret", "def", body);
            }),
        ),
        (
            "a definition presented as a theorem",
            Box::new(|r| {
                let d = r.decl("Priv.Pos.val").clone();
                let body = json!({"name": d["name"], "levelParams": d["levelParams"],
                    "type": d["type"], "value": d["value"], "all": [d["name"]]});
                r.retag("Priv.Pos.val", "thm", body);
            }),
        ),
        (
            "a recursor's K flag",
            Box::new(|r| r.decl("Priv.Ev.rec")["k"] = json!(true)),
        ),
        (
            "a recursor rule's right-hand side",
            Box::new(|r| {
                let rules = r.decl("Priv.Ev.rec")["rules"].clone();
                r.decl("Priv.Ev.rec")["rules"][0]["rhs"] = rules[1]["rhs"].clone();
            }),
        ),
        (
            "a constructor's field count",
            Box::new(|r| r.decl("Priv.Pair.mk")["numFields"] = json!(1)),
        ),
    ];
    let (mut by_leaf, mut by_aggregator) = (Vec::new(), Vec::new());
    for (what, edit) in edits {
        let altered = edited(&case, &second, |r| edit(r));
        match case.leaf(&altered, 2) {
            // A type error of one of the leaf's own proofs, and nothing else.
            Err(Refusal::Panic(_)) => by_leaf.push(what),
            Err(e) => panic!("{what}: {e:?}"),
            Ok(leaf) => {
                let err = aggregate_leaves(&case, &[first.clone(), leaf]).unwrap_err();
                assert!(err.to_string().contains("another digest"), "{what}: {err}");
                by_aggregator.push(what);
            }
        }
    }
    assert_eq!(
        by_aggregator,
        [
            "an opaque constant's value",
            "a definition's reducibility hint",
            "an opaque constant presented as a definition",
            "a recursor's K flag",
            "a recursor rule's right-hand side",
        ]
    );
    assert_eq!(
        by_leaf,
        [
            "a definition's value",
            "a theorem's type",
            "a definition presented as a theorem",
            "a constructor's field count",
        ]
    );
}
