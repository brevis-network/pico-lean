//! A proof cut into leaves against the unsplit check of the same proof: on every fixture, and
//! on the example exports when `PICO_LEAN_EXPORTS` names their directory, every cut into two
//! leaves and a sample of finer cuts give the unsplit statement.
//!
//! In a leaf a checked theorem is an axiom of its type from then on (sealing), so a proof cut
//! by the host is accepted or refused whatever the cut. The single run does not seal, so one
//! thing makes a split differ from it, in either direction: a check that unfolds the proof of
//! a private theorem, which a leaf holds as an axiom. The two fixtures with such a check have
//! their verdicts written down here, cut by cut, with sealing and without. One thing still
//! makes a split differ with sealing, and only for an export the host does not write: a leaf
//! that is not given a definition its assumptions name
//! (`a_leaf_without_a_definition_its_assumptions_name_is_accepted`).

mod common;
use std::collections::HashSet;

use common::*;
use pico_lean_statement::{
    aggregate, build_leaf_witness,
    canon::{parse_export, Analysis, Kind},
    name_key_of_str,
    pubenv::{build_public_env_with, LeafPruned},
    AggRequest, EnvLeaf, GuestRequest, LeafOptions, PublicEnvTree, PublicStatement, KERNEL_NAMES,
};

/// The cuts tried on a proof of `n` private units: none, every single boundary, one unit a
/// leaf, every second and third boundary, and six arbitrary sets of boundaries.
fn cuts_of(n: usize) -> Vec<Vec<usize>> {
    let mut cuts: Vec<Vec<usize>> = vec![vec![]];
    cuts.extend((1..n).map(|c| vec![c]));
    cuts.push((1..n).collect());
    cuts.push((1..n).filter(|c| c % 3 == 0).collect());
    cuts.push((1..n).filter(|c| c % 2 == 1).collect());
    let mut state = 0x9e37_79b9_7f4a_7c15u64 ^ n as u64;
    for one_in in [2, 2, 3, 4, 6, 9] {
        let mut pick = Vec::new();
        for c in 1..n {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            if (state >> 33).is_multiple_of(one_in) {
                pick.push(c);
            }
        }
        cuts.push(pick);
    }
    cuts.sort();
    cuts.dedup();
    cuts
}

/// The verdict of each cut: the statement, or the leaf that refused (`None` for the aggregator)
/// and how.
type Verdict = Result<Vec<u8>, (Option<usize>, Refusal)>;

fn verdicts(case: &Case, options: &LeafOptions, cuts: &[Vec<usize>]) -> Vec<Verdict> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out = std::sync::Mutex::new(vec![None; cuts.len()]);
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(c) = cuts.get(i) else { break };
                let v = case.split_with(options, c).map(|split| {
                    assert_eq!(split.aggregated.claims.len(), c.len() + 1);
                    assert!(oracle_accepts(&split.aggregated.claims, &split.leaves));
                    split.aggregated.statement.encode()
                });
                out.lock().unwrap()[i] = Some(v);
            });
        }
    });
    let out = out.into_inner().unwrap();
    out.into_iter().map(Option::unwrap).collect()
}

/// Cut `case` in every way of [`cuts_of`] and compare with the unsplit check. Returns the
/// number of splits compared, or `None` if the unsplit check refuses the export.
fn every_cut_agrees(name: &str, case: &Case) -> Option<usize> {
    let want = match case.unsplit() {
        Ok(s) => s.with_split_checker().encode(),
        Err(e) => {
            eprintln!(
                "{name}: the unsplit check refuses it ({}); not cut",
                e.message()
            );
            return None;
        }
    };
    let cuts = cuts_of(case.units.len());
    // The shipped programs seal: for these exports the verdict does not depend on the cut.
    for (c, v) in cuts
        .iter()
        .zip(&verdicts(case, &LeafOptions::default(), &cuts))
    {
        assert_eq!(v.as_ref().ok(), Some(&want), "{name}, cuts {c:?}: {v:?}");
    }
    // Without sealing a cut gives the same statement or is refused, and then only inside the
    // checker, where a check meets the proof of a private theorem: no rule of the leaf or of
    // the aggregator refuses an honest cut.
    let mut refused = 0;
    for (c, v) in cuts.iter().zip(&verdicts(case, &unsealed(), &cuts)) {
        match v {
            Ok(statement) => assert_eq!(statement, &want, "{name}, unsealed, cuts {c:?}"),
            Err((Some(_), Refusal::Panic(_))) => refused += 1,
            Err(e) => panic!("{name}, unsealed, cuts {c:?}: {e:?}"),
        }
    }
    eprintln!(
        "{name}: {} private units, {} splits; all agree with the unsplit check; without \
         sealing {} agree and {refused} are refused",
        case.units.len(),
        cuts.len(),
        cuts.len() - refused,
    );
    Some(cuts.len())
}

/// A case in which every declaration of the export is private.
fn all_private(export: &[u8], target: &str) -> Case {
    let tree = PublicEnvTree::new(Vec::new()).unwrap();
    Case::with_tree(&Records::parse(export).bytes(), tree, Vec::new(), target)
}

#[test]
fn every_cut_of_the_committed_fixtures_gives_the_unsplit_statement() {
    let chain = Case::new(&fixture("Chain"), &["Priv"], "Priv.target");
    assert_eq!(chain.units.len(), 19);
    assert!(every_cut_agrees("Chain", &chain).unwrap() >= 25);
    // The same proof with nothing public.
    every_cut_agrees(
        "Chain, all private",
        &all_private(&fixture("Chain"), "Priv.target"),
    )
    .unwrap();
    for (file, target) in [
        ("staged_containers", "Staged.c"),
        ("staged_private_inductives", "Staged.t"),
        ("ctor_level_ok_95", "Evil.t95"),
    ] {
        let export = std::fs::read(fixture_path("upstream", &format!("{file}.ndjson"))).unwrap();
        every_cut_agrees(file, &all_private(&export, target)).unwrap();
    }
    // The two proofs on which a leaf's sealing changes the verdict, written down cut by cut in
    // the next test: `W` passes only while a private theorem is an axiom, so the single run
    // refuses it and every cut accepts it; `Unfold` unfolds a private theorem's proof, so the
    // single run accepts it and every cut refuses it. The same proof with that theorem stated
    // as a definition is accepted by the single run and in every cut (the test after).
    let w = Case::new(&fixture("W"), &["Priv"], "Priv.w");
    assert!(every_cut_agrees("W", &w).is_none());
    let unfold = Case::new(&fixture("Unfold"), &["Priv"], "Priv.target");
    assert!(unfold.unsplit().is_ok());
    for v in verdicts(
        &unfold,
        &LeafOptions::default(),
        &cuts_of(unfold.units.len()),
    ) {
        assert!(matches!(v, Err((Some(_), Refusal::Panic(_)))), "{v:?}");
    }
}

/// The two known ways unfolding the proof of a private theorem changes a verdict, written down
/// cut by cut, so that any other difference is noticed. `Unfold` needs the proof of
/// `reach_zero` unfolded; `W` is true but checks only while `reach_zero` is an axiom. With
/// sealing, as the shipped leaf has it, neither verdict depends on the cut: `Unfold` is
/// refused and `W` accepted by every cut. Without sealing, as the single run has it, each
/// depends on whether a cut separates the theorem from the proof that meets it: the single run
/// accepts `Unfold` and refuses `W`.
#[test]
fn where_unfolding_a_private_theorem_changes_the_verdict() {
    // Private units of Unfold: 0 Reach, 1 depth, 2 reach_zero, 3 depth_zero, 4 target.
    let unfold = Case::new(&fixture("Unfold"), &["Priv"], "Priv.target");
    assert_eq!(unfold.unit_of("Priv.reach_zero"), 2);
    assert_eq!(unfold.unit_of("Priv.depth_zero"), 3);
    let cuts = [vec![], vec![1], vec![2], vec![3], vec![4], vec![1, 2, 3, 4]];
    // Sealed: refused in every cut, by the leaf that holds `depth_zero`.
    let holder = [0, 1, 1, 1, 0, 3];
    for (v, leaf) in verdicts(&unfold, &LeafOptions::default(), &cuts)
        .iter()
        .zip(holder)
    {
        assert!(
            matches!(v, Err((Some(l), Refusal::Panic(_))) if *l == leaf),
            "{v:?}"
        );
    }
    // Unsealed: accepted by the single run and in one leaf, with the statement a verifier
    // expects, and in the cuts that keep the two together.
    let want = PublicStatement::expected(
        &fixture("Unfold"),
        "Priv.target",
        unfold.tree.root(),
        &unfold.request.axiom_whitelist,
    );
    let want = want.unwrap();
    assert_eq!(unfold.unsplit().unwrap(), want);
    let want = want.with_split_checker().encode();
    let plain = verdicts(&unfold, &unsealed(), &cuts);
    let accepted: Vec<bool> = plain
        .iter()
        .map(|v| v.as_ref().ok() == Some(&want))
        .collect();
    assert_eq!(accepted, [true, true, true, false, true, false]);
    // The refusing leaf is the one that holds `depth_zero` without `reach_zero`.
    assert!(matches!(&plain[3], Err((Some(1), Refusal::Panic(_)))));
    assert!(matches!(&plain[5], Err((Some(3), Refusal::Panic(_)))));

    // Private units of W: 0 Reach, 1 reach_zero, 2 w.
    let w = Case::new(&fixture("W"), &["Priv"], "Priv.w");
    assert_eq!(w.unit_of("Priv.reach_zero"), 1);
    let cuts = [vec![], vec![1], vec![2], vec![1, 2]];
    // Sealed: accepted in every cut, with the statement a verifier expects for `w`.
    let expected = PublicStatement::expected(
        &fixture("W"),
        "Priv.w",
        w.tree.root(),
        &w.request.axiom_whitelist,
    );
    let expected = expected.unwrap().with_split_checker().encode();
    for v in verdicts(&w, &LeafOptions::default(), &cuts) {
        assert_eq!(v.ok(), Some(expected.clone()));
    }
    // Unsealed: refused by the single run, and while `w` is in a leaf with the proof of
    // `reach_zero`.
    assert!(matches!(w.unsplit(), Err(Refusal::Panic(_))));
    let plain = verdicts(&w, &unsealed(), &cuts);
    let accepted: Vec<bool> = plain
        .iter()
        .map(|v| v.as_ref().ok() == Some(&expected))
        .collect();
    assert_eq!(accepted, [false, false, true, true]);
    assert!(matches!(&plain[0], Err((Some(0), Refusal::Panic(_)))));
}

/// What the author of a proof like `Unfold`, which a leaf refuses, is told to do, tried: the
/// same proof with `reach_zero` stated as a definition. A definition's value is bound by its
/// digest and stays visible, to the later declarations of a leaf and to the leaves that assume
/// it, so the proof is accepted by the single run and in every cut.
#[test]
fn a_proof_that_unfolds_a_definition_is_accepted_in_every_cut() {
    // `Unfold` is refused only for sealing, which is when the advice is given: the single run,
    // which does not seal, accepts it.
    let unfold = Case::new(&fixture("Unfold"), &["Priv"], "Priv.target");
    let export = pico_lean_statement::encode_export(&unfold.pruned.export).unwrap();
    let only_for_sealing = |case: &Case, export: &[u8]| {
        pico_lean_statement::passes_without_sealing(&case.request, export, &case.pruned.witness)
    };
    assert!(unfold.unsplit().is_ok());
    assert!(matches!(
        unfold.split(&[]),
        Err((Some(0), Refusal::Panic(_)))
    ));
    assert!(only_for_sealing(&unfold, &export));
    assert!(pico_lean_statement::UNFOLDING_ADVICE.contains("as a definition"));
    // A proof that is wrong either way is not: `Forged` proves a false statement.
    let forged = Case::new(&fixture("Forged"), &["Priv"], "Priv.target");
    let export = pico_lean_statement::encode_export(&forged.pruned.export).unwrap();
    assert!(forged.unsplit().is_err());
    assert!(!only_for_sealing(&forged, &export));

    // The advice followed.
    let as_def = Case::new(&fixture("UnfoldDef"), &["Priv"], "Priv.target");
    assert_eq!(as_def.units, unfold.units, "the same declarations");
    let splits = every_cut_agrees("UnfoldDef", &as_def).expect("the single run accepts it");
    assert_eq!(splits, cuts_of(as_def.units.len()).len());
    // It is the statement of `Unfold`: the target's type does not mention `reach_zero`.
    assert_eq!(
        as_def.unsplit().unwrap().statement_digest,
        PublicStatement::expected(
            &fixture("Unfold"),
            "Priv.target",
            unfold.tree.root(),
            &unfold.request.axiom_whitelist
        )
        .unwrap()
        .statement_digest
    );
}

/// With sealing, what can still make a split accept a proof the single run refuses: a leaf
/// whose export leaves out a definition that a declaration it assumes refers to. `WDefs` is `W`
/// with `reach_zero` a definition in two steps, `reach_zero := reach_in` and
/// `reach_in := Reach.intro zero`. With both values in reach, `w` is refused: by the single
/// run and in every cut the host makes. A second leaf that assumes the two definitions and is
/// not given the record of `reach_in` cannot unfold it, takes it for a constant of unknown
/// value, and accepts `w`; the aggregator accepts the pair, because the leaf assumes nothing
/// but what the first established.
///
/// This is accepted today, by decision: a leaf is given only what its checks look up, and
/// what it derives with a constant it knows nothing of holds for any value of it, so `w` is
/// well typed given the declarations before it. The test pins that behaviour: a rule that
/// required every name an unchecked declaration refers to would refuse this leaf, and should
/// be a deliberate change.
#[test]
fn a_leaf_without_a_definition_its_assumptions_name_is_accepted() {
    // Private units of WDefs: 0 Reach, 1 reach_in, 2 reach_zero, 3 w, 4 t.
    let case = Case::new(&fixture("WDefs"), &["Priv"], "Priv.t");
    assert_eq!(case.unit_of("Priv.reach_in"), 1);
    assert_eq!(case.unit_of("Priv.reach_zero"), 2);
    assert_eq!(case.unit_of("Priv.w"), 3);
    assert_eq!(case.units.len(), 5);

    // Whole, and in every cut the host makes: refused, by the leaf that holds `w`.
    assert!(matches!(case.unsplit(), Err(Refusal::Panic(_))));
    let cuts = [vec![], vec![1], vec![2], vec![3], vec![4], vec![1, 2, 3, 4]];
    let holder = [0, 1, 1, 1, 0, 3];
    for (v, leaf) in verdicts(&case, &LeafOptions::default(), &cuts)
        .iter()
        .zip(holder)
    {
        assert!(
            matches!(v, Err((Some(l), Refusal::Panic(_))) if *l == leaf),
            "{v:?}"
        );
    }

    // Leaf 1, honest: `Reach`, `reach_in`, `reach_zero`.
    let leaves = case.leaves(&[3]);
    let first = case.leaf(&leaves[0], 1).unwrap();
    // Leaf 2 with the record of `reach_in` left out of its export. It still assumes
    // `reach_zero`, whose value names `reach_in`.
    let mut records = Records::parse(&leaves[1].export);
    records.remove("Priv.reach_in");
    let export = records.bytes();
    let assumed: HashSet<Vec<u8>> = first.established.iter().map(|e| e.key.clone()).collect();
    let witness = build_leaf_witness(&case.tree, &export, &assumed).unwrap();
    let second = case.leaf(&LeafPruned { export, witness }, 2).unwrap();
    assert!(second.record.target.is_some());
    let key = |n: &str| name_key_of_str(n);
    assert!(second
        .assumed
        .iter()
        .any(|e| e.key == key("Priv.reach_zero")));
    assert!(!second.assumed.iter().any(|e| e.key == key("Priv.reach_in")));

    // The aggregator accepts the two, with the statement a verifier expects for `t`.
    let request = AggRequest::from_leaves(0, &case.request, &[first.clone(), second.clone()]);
    let aggregated = aggregate(&programs(), &request).unwrap();
    assert!(oracle_accepts(&aggregated.claims, &[first, second]));
    let expected = PublicStatement::expected(
        &fixture("WDefs"),
        "Priv.t",
        case.tree.root(),
        &case.request.axiom_whitelist,
    );
    assert_eq!(
        aggregated.statement.encode(),
        expected.unwrap().with_split_checker().encode()
    );
}

/// The exports of the test fixtures and of the shipped examples, with the sample's own
/// namespace private, and again with the last units of the library private as well.
#[test]
#[ignore = "needs PICO_LEAN_EXPORTS"]
fn every_cut_of_the_example_exports_gives_the_unsplit_statement() {
    let dir = std::env::var_os("PICO_LEAN_EXPORTS")
        .map(std::path::PathBuf::from)
        .expect("set PICO_LEAN_EXPORTS to the directory tests/scripts/gen_exports.sh wrote");
    let samples = [
        ("T1-solution", "Foo", "Foo.my_add_comm"),
        ("T1-altproof", "Foo", "Foo.my_add_comm"),
        ("T1-posinductives", "Foo", "Foo.my_add_comm"),
        ("T1-privinductive", "Foo", "Foo.my_add_comm"),
        ("T2-solution", "Bar", "Bar.sumList_reverse"),
        ("T2dup-solution", "Bar", "Bar.sumList_reverse"),
        ("EX-quick-MyProof", "Quick", "Quick.eq_chain"),
        ("EX-sum-list-reverse-MyProof", "Bar", "Bar.sumList_reverse"),
    ];
    let (mut exports, mut splits) = (0, 0);
    for (file, namespace, target) in samples {
        let path = dir.join(format!("{file}.ndjson"));
        let Ok(export) = std::fs::read(&path) else {
            eprintln!("{}: not there, skipped", path.display());
            continue;
        };
        exports += 1;
        let case = Case::new(&export, &[namespace], target);
        splits += every_cut_agrees(file, &case).unwrap_or_else(|| panic!("{file}: refused"));

        // More of the proof private: 40 more units, taken from the end of the export, that
        // may be private (no axiom, no `Quot` record, no name the kernel treats specially) and
        // that nothing public refers to, as in a real public environment. They are library
        // lemmas and definitions the proof uses.
        let a = Analysis::new(&parse_export(&export).unwrap()).unwrap();
        let kernel: HashSet<Vec<u8>> = KERNEL_NAMES.iter().map(|n| name_key_of_str(n)).collect();
        let members = |u: usize| a.units[u].0..a.units[u].1;
        let mut used_by: Vec<Vec<usize>> = vec![Vec::new(); a.units.len()];
        for i in 0..a.keys.len() {
            let deps = a.type_deps[i]
                .iter()
                .chain(&a.meaning_deps[i])
                .chain(&a.proof_deps[i]);
            for d in deps.flatten() {
                used_by[a.unit_of[*d]].push(a.unit_of[i]);
            }
        }
        let mut order: Vec<usize> = (0..a.units.len()).collect();
        order.sort_by_key(|&u| std::cmp::Reverse(a.units[u].0));
        let mut is_private: Vec<bool> = (0..a.units.len())
            .map(|u| members(u).any(|i| a.names[i].split('.').any(|c| c == namespace)))
            .collect();
        let mut more = 0;
        for u in order {
            let may = members(u).all(|i| {
                !matches!(a.kinds[i], Kind::Axiom | Kind::Quot) && !kernel.contains(&a.keys[i])
            });
            if more < 40 && !is_private[u] && may && used_by[u].iter().all(|&d| is_private[d]) {
                is_private[u] = true;
                more += 1;
            }
        }
        let private: HashSet<&str> = (0..a.units.len())
            .filter(|&u| is_private[u])
            .flat_map(|u| a.names[members(u)].iter().map(String::as_str))
            .collect();
        let env = build_public_env_with(&export, None, false).unwrap();
        let leaves: Vec<EnvLeaf> = env
            .tree
            .leaves()
            .iter()
            .filter(|l| !private.contains(l.name.as_str()))
            .cloned()
            .collect();
        let tree = PublicEnvTree::new(leaves).unwrap();
        let wider = Case::with_tree(&export, tree, env.whitelist, target);
        let name = format!("{file}, 40 more units private");
        splits += every_cut_agrees(&name, &wider).unwrap_or_else(|| panic!("{name}: refused"));
    }
    eprintln!("{splits} splits of {exports} example exports compared with the unsplit check");
    assert!(exports > 0, "no example export in PICO_LEAN_EXPORTS");
}

/// A false lemma that no leaf establishes cannot be assumed by any route. A leaf is given
/// `bad : Same (depth N.zero reach_zero) two` as an assumed theorem and proves the false
/// `Same one two` from it: the leaf itself is an honest run and is accepted. The aggregator
/// refuses it, and with `bad` left out of the list it is told, its claim names no record.
#[test]
fn a_false_lemma_nobody_established_cannot_be_assumed() {
    let case = |export: &str| {
        let (tree, whitelist) = library(&fixture("Forged"), &["Priv"]);
        Case::with_tree(&fixture(export), tree, whitelist, "Priv.target")
    };
    let (honest, forged) = (case("Unfold"), case("Forged"));
    // Its proof of `depth_zero` unfolds the proof of `reach_zero`, so it is run by a leaf
    // program that does not seal. What matters below is the second leaf.
    let first = honest
        .leaf_with(&unsealed(), &honest.leaves(&[4])[0], 1)
        .unwrap();

    // The second leaf: `target` established; `bad` assumed beside what the first established.
    let mut records = Records::parse(&forged.pruned.export);
    records.remove("Priv.harmless");
    let export = records.bytes();
    let mut assumed: HashSet<Vec<u8>> = first.established.iter().map(|e| e.key.clone()).collect();
    assumed.insert(name_key_of_str("Priv.bad"));
    let witness = build_leaf_witness(&forged.tree, &export, &assumed).unwrap();
    let second = forged.leaf(&LeafPruned { export, witness }, 2).unwrap();
    assert!(second.record.target.is_some());
    assert!(second
        .assumed
        .iter()
        .any(|e| e.key == name_key_of_str("Priv.bad")));

    // Told the truth, the aggregator refuses.
    let request = AggRequest::from_leaves(0, &forged.request, &[first.clone(), second.clone()]);
    let err = aggregate(&programs(), &request).unwrap_err();
    assert!(
        err.to_string().contains("no earlier leaf established"),
        "{err}"
    );
    // Alone, or first: the same.
    for leaves in [vec![second.clone()], vec![second.clone(), first.clone()]] {
        let request = AggRequest::from_leaves(0, &forged.request, &leaves);
        assert!(aggregate(&programs(), &request).is_err());
    }
    // Told a list without `bad`, its walk passes, and the record it rebuilds for the second
    // leaf is not the record that leaf committed.
    let mut request = AggRequest::from_leaves(0, &forged.request, &[first.clone(), second.clone()]);
    request.leaves[1]
        .assumed
        .retain(|e| e.key != name_key_of_str("Priv.bad"));
    let a = aggregate(&programs(), &request).unwrap();
    assert_eq!(a.claims[0].record_digest, first.record.digest());
    assert_ne!(a.claims[1].record_digest, second.record.digest());
    assert!(!oracle_accepts(&a.claims, &[first, second]));
}

/// Another theorem of the same proof: only the leaf that establishes it is run again, and the
/// stored result of the leaf that reported the old target is used as it is. Without that run
/// the aggregator refuses: a digest reported for one name is not committed under another.
#[test]
fn another_target_needs_only_its_own_leaf_again() {
    let export = fixture("Chain");
    let case = Case::new(&export, &["Priv"], "Priv.target");
    let leaves = case.leaves(&[5, 12]);
    let old: Vec<_> = leaves.iter().map(|l| case.leaf(l, 7).unwrap()).collect();
    assert!(old[2].record.target.is_some() && old[1].record.target.is_none());
    let expected = |target: &str| {
        let whitelist = &case.request.axiom_whitelist;
        PublicStatement::expected(&export, target, case.tree.root(), whitelist).unwrap()
    };
    let agg = |target: &str, leaves: &[_]| {
        let request = GuestRequest {
            target: target.into(),
            ..case.request.clone()
        };
        aggregate(&programs(), &AggRequest::from_leaves(0, &request, leaves))
    };
    // The split commits what a verifier computes from the export for the same target.
    let a = agg("Priv.target", &old).unwrap();
    assert_eq!(a.statement, expected("Priv.target").with_split_checker());
    assert_eq!(
        a.statement.encode(),
        case.unsplit().unwrap().with_split_checker().encode()
    );

    // The new target is established by the second leaf. With the stored leaves alone, the
    // aggregator has no report for it, and does not take the old one.
    let new = "Priv.add_zero";
    assert_eq!(case.unit_of(new), 11);
    let err = agg(new, &old).unwrap_err();
    assert!(
        err.to_string().contains("no leaf reports the target"),
        "{err}"
    );
    assert_ne!(
        expected(new).statement_digest,
        old[2].record.target.unwrap().statement_digest
    );

    // The second leaf run again with the new target; the first and the third as stored.
    let request = GuestRequest {
        target: new.into(),
        ..case.request.clone()
    };
    let options = LeafOptions::default();
    let again = run_leaf(&options, &request, &leaves[1].export, &leaves[1].witness, 8).unwrap();
    let mixed = [old[0].clone(), again, old[2].clone()];
    let a = agg(new, &mixed).unwrap();
    assert_eq!(a.statement, expected(new).with_split_checker());
    assert!(oracle_accepts(&a.claims, &mixed));
    // The stored third leaf still reports the old target, and with these leaves the old
    // target can still be aggregated.
    assert_eq!(
        agg("Priv.target", &mixed).unwrap().statement,
        expected("Priv.target").with_split_checker()
    );
}

/// What the aggregator's work is for a given cut: entries and bytes hashed, per cut of the
/// chain fixture. The numbers a host needs to estimate the aggregator's run.
#[test]
fn the_aggregators_work_per_cut() {
    let case = Case::new(&fixture("Chain"), &["Priv"], "Priv.target");
    let names: u64 = case.units.iter().map(|u| u.len() as u64).sum();
    for cuts in [vec![], vec![9], vec![5, 12], (1..19).collect::<Vec<_>>()] {
        let split = case.split(&cuts).unwrap();
        let work = split.request.work();
        let established: u64 = work.leaves.iter().map(|l| l.established).sum();
        let assumed: u64 = work.leaves.iter().map(|l| l.assumed).sum();
        // Every private name is established once, whatever the cut; assumptions grow with it.
        assert_eq!(established, names);
        assert_eq!(work.entries(), established + assumed);
        eprintln!(
            "{} leaves: {established} established and {assumed} assumed entries, {} bytes \
             hashed, request of {} bytes",
            cuts.len() + 1,
            work.bytes_hashed(),
            work.request_bytes
        );
        if cuts.is_empty() {
            assert_eq!(assumed, 0);
        }
    }
}

/// One thing changed at random in an accepted split: a name moved between the lists of a
/// leaf's witness, a record dropped from a leaf's export, the theorem a leaf is asked to
/// report, an entry of the lists the aggregator is told, a leaf dropped, repeated or moved.
/// A change is refused, by a leaf, by the aggregator or because a claim names a record no leaf
/// run committed, unless it left what the aggregator walks as it was: then the aggregator is
/// given the honest lists again, apart from a report of a theorem that is not its target,
/// which it ignores, and commits the statement of the unsplit check. The walk's rules
/// themselves are held by `split_coverage.rs`, against the rules written out plainly.
#[test]
fn a_changed_split_is_refused_unless_the_lists_are_unchanged() {
    let case = Case::new(&fixture("Chain"), &["Priv"], "Priv.target");
    let want = case.unsplit().unwrap().with_split_checker().encode();
    let inputs = case.leaves(&[5, 12]);
    let private: Vec<String> = case.units.iter().flatten().cloned().collect();
    let options = LeafOptions::default();
    // The lists the aggregator is given for the unchanged split.
    let honest: Vec<_> = inputs
        .iter()
        .enumerate()
        .map(|(i, l)| run_leaf(&options, &case.request, &l.export, &l.witness, i as u8).unwrap())
        .collect();
    let honest = AggRequest::from_leaves(0, &case.request, &honest);
    let mut state = 0x243f_6a88_85a3_08d3u64;
    let mut rand = |n: usize| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((state >> 33) as usize) % n
    };
    let (mut accepted, mut refused, mut kinds) = (0, 0, [0usize; 7]);
    for round in 0..400 {
        let mut leaves: Vec<(GuestRequest, LeafPruned)> = inputs
            .iter()
            .map(|l| {
                let copy = LeafPruned {
                    export: l.export.clone(),
                    witness: l.witness.clone(),
                };
                (case.request.clone(), copy)
            })
            .collect();
        let kind = rand(7);
        let j = rand(leaves.len());
        match kind {
            // A name moved from one list of the witness to another.
            0 => {
                let w = &mut leaves[j].1.witness;
                match rand(3) {
                    0 if !w.public.is_empty() => {
                        let (k, _) = w.public.remove(rand(w.public.len()));
                        w.assumed.push(k);
                    }
                    1 if !w.assumed.is_empty() => {
                        let k = w.assumed.remove(rand(w.assumed.len()));
                        let proof = case.tree.non_membership(&k).unwrap();
                        w.established.push((k, proof));
                    }
                    _ => {
                        let (k, _) = w.established.remove(rand(w.established.len()));
                        w.assumed.push(k);
                    }
                }
            }
            // A declaration dropped from a leaf's export, with the witness that fits.
            1 => {
                let mut records = Records::parse(&leaves[j].1.export);
                let declared: Vec<usize> = (0..records.lines.len())
                    .filter(|&i| {
                        let l = &records.lines[i];
                        ["axiom", "def", "thm", "opaque", "inductive"]
                            .iter()
                            .any(|t| l.get(t).is_some())
                    })
                    .collect();
                records.lines.remove(declared[rand(declared.len())]);
                let export = records.bytes();
                let assumed: HashSet<Vec<u8>> =
                    leaves[j].1.witness.assumed.iter().cloned().collect();
                let Ok(witness) = build_leaf_witness(&case.tree, &export, &assumed) else {
                    refused += 1;
                    continue;
                };
                leaves[j].1 = LeafPruned { export, witness };
            }
            // Another theorem to report.
            2 => leaves[j].0.target = private[rand(private.len())].clone(),
            _ => {}
        }
        let mut runs = Vec::new();
        for (i, (request, leaf)) in leaves.iter().enumerate() {
            runs.push(run_leaf(
                &options,
                request,
                &leaf.export,
                &leaf.witness,
                i as u8,
            ));
        }
        if runs.iter().any(|r| r.is_err()) {
            refused += 1;
            continue;
        }
        let runs: Vec<_> = runs.into_iter().map(Result::unwrap).collect();
        let mut request = AggRequest::from_leaves(0, &case.request, &runs);
        match kind {
            // The lists the aggregator is told, edited after the leaves ran.
            3 => {
                let l = &mut request.leaves[j];
                let list = if rand(2) == 0 && !l.assumed.is_empty() {
                    &mut l.assumed
                } else {
                    &mut l.established
                };
                let at = rand(list.len());
                match rand(4) {
                    0 => drop(list.remove(at)),
                    1 => list[at].digest[rand(32)] ^= 1,
                    2 => list.push(list[at].clone()),
                    _ => list.swap(at, 0),
                }
            }
            // A leaf dropped, given twice, or moved.
            4 => drop(request.leaves.remove(j)),
            5 => request
                .leaves
                .insert(rand(request.leaves.len()), request.leaves[j].clone()),
            6 => request.leaves.swap(j, rand(inputs.len())),
            _ => {}
        }
        match aggregate(&programs(), &request) {
            Ok(a) if oracle_accepts(&a.claims, &runs) => {
                assert_eq!(a.statement.encode(), want, "round {round}, kind {kind}");
                // Accepted: then nothing the walk reads has changed.
                let mut walked = request.clone();
                for (leaf, was) in walked.leaves.iter_mut().zip(&honest.leaves) {
                    if was.target.is_none() {
                        leaf.target = None;
                    }
                }
                assert_eq!(walked, honest, "round {round}, kind {kind}");
                accepted += 1;
                kinds[kind] += 1;
            }
            _ => refused += 1,
        }
    }
    eprintln!("{accepted} splits accepted, each with the honest lists and the unsplit statement (by kind of change: {kinds:?}), {refused} refused");
    assert!(
        accepted > 20 && refused > 200,
        "{accepted} accepted, {refused} refused"
    );
}
