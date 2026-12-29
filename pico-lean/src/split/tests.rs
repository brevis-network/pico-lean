//! The split check on real exports: every cut gives the statement of the unsplit check, a leaf
//! reduced to what its checks look up checks each declaration as the unsplit run does, and what
//! is not an honest split is refused by the leaf check or by the aggregator, never by the host.

use std::{
    collections::{BTreeSet, HashMap},
    ops::Range,
    path::{Path, PathBuf},
};

use super::*;
use crate::{
    cutter::Budgets,
    leaf::{Counted, Counter, InProcess, LeafInput, Outcome, Runner, QUIET},
    precheck,
    profile::Profile,
    stmt::{
        pubenv::{build_public_env_with, lookup::Lookups, private_units, prune_for_guest},
        AxiomSpec, CheckEvent, EnvLeaf, PublicWitness,
    },
    table::{self, Built},
};

/// An export with a public environment, a request and the cutter's table: what a split starts
/// from. The table has no measurements (no profile was run), which no test here needs.
struct Case {
    tree: PublicEnvTree,
    request: GuestRequest,
    guest_export: Vec<u8>,
    witness: PublicWitness,
    built: Built,
    budgets: Budgets,
}

/// No budget binds.
fn no_budgets() -> Budgets {
    Budgets {
        cycles: u64::MAX,
        heap: u64::MAX,
        heap_alone: u64::MAX,
        row_limit: u64::MAX,
        row_margin_percent: 0,
        chunk_log2: 23,
    }
}

/// Keep the checker's expected panics off the test output.
fn quiet() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if std::thread::current().name() != Some(QUIET) {
                previous(info);
            }
        }));
    });
}

impl Case {
    /// `export` with every unit public none of whose names has a component in `private`.
    fn new(export: &[u8], private: &[&str], target: &str) -> Self {
        let env = build_public_env_with(export, None, false).unwrap();
        let leaves: Vec<EnvLeaf> = env
            .tree
            .leaves()
            .iter()
            .filter(|l| !l.name.split('.').any(|c| private.contains(&c)))
            .cloned()
            .collect();
        Self::with_tree(
            export,
            PublicEnvTree::new(leaves).unwrap(),
            env.whitelist,
            target,
        )
    }

    /// `export` with nothing public.
    fn all_private(export: &[u8], target: &str) -> Self {
        Self::with_tree(
            export,
            PublicEnvTree::new(Vec::new()).unwrap(),
            vec![],
            target,
        )
    }

    fn with_tree(
        export: &[u8],
        tree: PublicEnvTree,
        whitelist: Vec<AxiomSpec>,
        target: &str,
    ) -> Self {
        quiet();
        let pruned = prune_for_guest(export, &tree).unwrap();
        let binary = stmt::encode_export(&pruned.export).unwrap();
        let built = table::build(
            &pruned.export,
            binary.len() as u64,
            private_units(&pruned.export, &tree).unwrap(),
            &Profile::default(),
            target,
            false,
        )
        .unwrap();
        Case {
            request: GuestRequest {
                target: target.into(),
                axiom_whitelist: whitelist,
                public_env_root: tree.root(),
            },
            tree,
            guest_export: pruned.export,
            witness: pruned.witness,
            built,
            budgets: no_budgets(),
        }
    }

    /// What the profile run gives of this case, made in this process: the statement, and per
    /// checked declaration the declarations its check looked up. Nothing else is measured.
    fn profile(&self) -> Profile {
        use crate::profile::Row;
        let binary = stmt::encode_export(&self.guest_export).unwrap();
        let declarations = self.witness.public.len() + self.witness.private.len();
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .name(QUIET.into())
                .stack_size(256 << 20)
                .spawn_scoped(scope, || {
                    let mut profile = Profile::default();
                    let statement = Lookups::new(declarations).record(|| {
                        stmt::check_export_binary_sealed_observed(
                            &self.request,
                            &binary,
                            &self.witness,
                            &mut |event| match event {
                                CheckEvent::Before(_) => Lookups::take(|_| {}),
                                CheckEvent::After(index) => Lookups::take(|found| {
                                    profile.rows.push(Row {
                                        index: index as u64,
                                        ..Row::default()
                                    });
                                    profile.lookups.push(found.to_vec());
                                }),
                                _ => {}
                            },
                        )
                        .unwrap()
                    });
                    profile.statement = statement.encode();
                    profile
                })
                .unwrap()
                .join()
                .unwrap()
        })
    }

    /// The same case with its leaves given only what their checks look up: the unsplit check
    /// is run once with the checker's recorder, as the profile run does, and the table built
    /// from the lookups of every check.
    fn by_lookups(mut self) -> Self {
        let binary = stmt::encode_export(&self.guest_export).unwrap();
        self.built = table::build(
            &self.guest_export,
            binary.len() as u64,
            private_units(&self.guest_export, &self.tree).unwrap(),
            &self.profile(),
            &self.request.target,
            true,
        )
        .unwrap();
        assert!(self.built.table.by_lookups);
        self
    }

    /// The number of private units.
    fn units(&self) -> usize {
        self.built.table.private.len()
    }

    fn job(&self) -> Job<'_> {
        Job {
            guest_export: &self.guest_export,
            tree: &self.tree,
            request: &self.request,
            table: &self.built.table,
            model: &self.built.model,
            budgets: &self.budgets,
            keys: &self.built.keys,
            jobs: 4,
            counter: None,
            on_counting_start: None,
            on_ready_leaf: None,
        }
    }

    /// What every split of this case commits, encoded: the statement the verifier expects for
    /// the target, under the split checker's identity. The single run commits the same bytes
    /// under its own identity where it accepts the proof.
    fn split_statement(&self) -> Result<Vec<u8>, String> {
        stmt::PublicStatement::expected(
            &self.guest_export,
            &self.request.target,
            self.request.public_env_root,
            &self.request.axiom_whitelist,
        )
        .map(|s| s.with_split_checker().encode())
        .map_err(|e| e.to_string())
    }

    /// The statement of the single run, encoded; a refusal as its message.
    fn unsplit(&self) -> Result<Vec<u8>, String> {
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .name(QUIET.into())
                .stack_size(256 << 20)
                .spawn_scoped(scope, || {
                    stmt::check_export(&self.request, &self.guest_export, &self.witness)
                })
                .unwrap()
                .join()
        })
        .map_err(|_| "the checker panicked".to_string())?
        .map(|s| s.encode())
        .map_err(|e| e.to_string())
    }

    /// The split with a new leaf at each of `cuts`, through `runner`.
    fn split(&self, cuts: &[usize], runner: &dyn Runner) -> Result<Checked, Failure> {
        let leaves = cutter::leaves_at(&self.built.table, &self.built.model, &self.budgets, cuts);
        check(&self.job(), leaves, runner)
    }
}

fn tracked(dir: &str, file: &str) -> Vec<u8> {
    let path = PathBuf::from(format!(
        "{}/../guest/statement/tests/{dir}/{file}.ndjson",
        env!("CARGO_MANIFEST_DIR")
    ));
    std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The directory `tests/scripts/gen_exports.sh` wrote its exports to, which
/// `PICO_LEAN_EXPORTS` names. `None`, with a line that says what is missing, when it names
/// none: the tests that read an export are ignored unless asked for, so that a run without
/// the exports does not count them as passed, and asked for without the directory they end
/// here.
fn exports() -> Option<PathBuf> {
    let Some(dir) = std::env::var_os("PICO_LEAN_EXPORTS") else {
        eprintln!(
            "not run: PICO_LEAN_EXPORTS has to name the directory tests/scripts/gen_exports.sh \
             wrote its exports to"
        );
        return None;
    };
    Some(PathBuf::from(dir))
}

/// An export of that directory. One that is missing there fails the test.
fn generated(exports: &Path, file: &str) -> Vec<u8> {
    let path = exports.join(file);
    std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The cuts the tests try on `n` units: none, every way of cutting into two leaves, one unit a
/// leaf, and a new leaf at every second and at every third unit.
fn cuts_of(n: usize) -> Vec<Vec<usize>> {
    let mut cuts: Vec<Vec<usize>> = vec![vec![]];
    cuts.extend((1..n).map(|c| vec![c]));
    cuts.push((1..n).collect());
    cuts.push((1..n).filter(|c| c % 2 == 1).collect());
    cuts.push((1..n).filter(|c| c % 3 == 0).collect());
    cuts.sort();
    cuts.dedup();
    cuts
}

/// What a check did, by name: the declarations whose check returned, in order, each with the
/// declarations its check looked up in the environment; and the declaration whose check did not
/// return, if the run ended in one, with what it had looked up by then.
#[derive(Debug, Default, PartialEq)]
struct Trace {
    passed: Vec<(String, BTreeSet<String>)>,
    refused: Option<(String, BTreeSet<String>)>,
}

/// The names of an export's declarations, by index.
fn names_of(export_ndjson: &[u8]) -> Vec<String> {
    let ef = stmt::parse_export(export_ndjson).unwrap();
    stmt::canon::Analysis::new(&ef).unwrap().names.clone()
}

/// Follow `check`, a check of an export whose declarations are `names`, with the checker's
/// recorder. Also whether the check accepted.
fn trace<T: Send, E: Send>(
    names: &[String],
    check: impl FnOnce(&mut dyn FnMut(CheckEvent)) -> Result<T, E> + Send,
) -> (Trace, bool) {
    let by_name = |found: &[u32]| -> BTreeSet<String> {
        found.iter().map(|&i| names[i as usize].clone()).collect()
    };
    let follow = || {
        let mut lookups = Lookups::new(names.len());
        let mut trace = Trace::default();
        let mut current = None;
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            lookups.record(|| {
                check(&mut |event| match event {
                    CheckEvent::Before(i) => {
                        Lookups::take(|_| {});
                        current = Some(i);
                    }
                    CheckEvent::After(i) => Lookups::take(|found| {
                        trace.passed.push((names[i].clone(), by_name(found)));
                        current = None;
                    }),
                    _ => {}
                })
            })
        }));
        if let Some(i) = current {
            trace.refused = Some((names[i].clone(), by_name(lookups.pending())));
        }
        (trace, matches!(result, Ok(Ok(_))))
    };
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name(QUIET.into())
            .stack_size(256 << 20)
            .spawn_scoped(scope, follow)
            .unwrap()
            .join()
            .unwrap()
    })
}

impl Case {
    /// The single check with a checked theorem sealed, as the profile run and every leaf check
    /// it, followed.
    fn trace(&self) -> (Trace, bool) {
        let binary = stmt::encode_export(&self.guest_export).unwrap();
        trace(&names_of(&self.guest_export), |observe| {
            stmt::check_export_binary_sealed_observed(
                &self.request,
                &binary,
                &self.witness,
                observe,
            )
        })
    }

    /// The check of the leaf of `units`, given of what its units reach only the declarations
    /// with a name key in `wanted`, followed.
    fn trace_leaf(&self, units: Range<usize>, wanted: &HashSet<Vec<u8>>) -> (Trace, bool) {
        let input = LeafInput::build(
            &self.guest_export,
            &self.tree,
            &self.request,
            units,
            Some(wanted),
        )
        .unwrap();
        follow_leaf(&input)
    }
}

/// The check of a leaf on its input, followed.
fn follow_leaf(input: &LeafInput) -> (Trace, bool) {
    let request = stmt::decode_request(&input.request).unwrap();
    let witness = stmt::decode_leaf_witness(&input.witness).unwrap();
    trace(&names_of(&input.export_ndjson), |observe| {
        stmt::check_leaf_observed(&request, &input.export, &witness, &input.salt, observe)
    })
}

/// The argument for reducing a leaf's input, held on every leaf of every cut of `case`: given
/// only what the tool gives it ([`wanted`]), the leaf's check of each declaration returns as
/// the unsplit check's does, having looked up the same declarations. Returns the leaves run.
fn reduced_leaves_check_as_the_unsplit_run(name: &str, case: &Case) -> usize {
    let (whole, accepted) = case.trace();
    assert!(accepted && whole.refused.is_none(), "{name}: unsplit");
    // The recorder was on: some check looked something up.
    assert!(whole.passed.iter().any(|(_, found)| !found.is_empty()));
    let mut leaves = 0;
    for cuts in cuts_of(case.units()) {
        let mut bounds = vec![0];
        bounds.extend(&cuts);
        bounds.push(case.units());
        // Every declaration the leaves check, in the order of the leaves.
        let mut passed = Vec::new();
        for w in bounds.windows(2) {
            let units = w[0]..w[1];
            let wanted = wanted(&case.job(), &units).expect("the case's leaves are reduced");
            let (leaf, accepted) = case.trace_leaf(units.clone(), &wanted);
            assert!(accepted, "{name}, cuts {cuts:?}, leaf {units:?}: {leaf:?}");
            assert_eq!(leaf.refused, None);
            passed.extend(leaf.passed);
            leaves += 1;
        }
        // The same declarations, each once, in the same order, each with the same lookups.
        assert_eq!(passed, whole.passed, "{name}, cuts {cuts:?}");
    }
    leaves
}

/// Every cut of [`cuts_of`]: each must be accepted with the single run's statement under the
/// split checker. Returns the number of splits tried.
fn every_cut_agrees(name: &str, case: &Case) -> usize {
    let want = case
        .split_statement()
        .unwrap_or_else(|e| panic!("{name}: unsplit: {e}"));
    let cuts = cuts_of(case.units());
    for c in &cuts {
        let split = case
            .split(c, &InProcess)
            .unwrap_or_else(|f| panic!("{name}, cuts {c:?}: {f:?}"));
        assert_eq!(split.statement.encode(), want, "{name}, cuts {c:?}");
        assert_eq!(split.leaves.len(), c.len() + 1, "{name}, cuts {c:?}");
        // Every private declaration is established by exactly one leaf.
        let established: usize = split
            .leaves
            .iter()
            .map(|l| l.checked.established.len())
            .sum();
        assert_eq!(
            established,
            case.built.position_of.len(),
            "{name}, cuts {c:?}"
        );
        assert!(split.notes.is_empty());
        assert_eq!(split.refused_when_reduced(), [0usize; 0]);
    }
    cuts.len()
}

#[test]
fn every_cut_of_the_tracked_fixtures_gives_the_split_statement() {
    let chain = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    assert!(chain.units() >= 15, "{} units", chain.units());
    let mut tried = every_cut_agrees("Chain", &chain);
    for (file, target) in [
        ("staged_containers", "Staged.c"),
        ("staged_private_inductives", "Staged.t"),
    ] {
        let case = Case::all_private(&tracked("upstream", file), target);
        tried += every_cut_agrees(file, &case);
    }
    // A true statement whose proof is accepted while the private theorem it uses is an axiom:
    // with checked theorems sealed, that is in the single run and in every cut.
    let w = Case::new(&tracked("split", "W"), &["Priv"], "Priv.w");
    tried += every_cut_agrees("W", &w);
    eprintln!("{tried} splits of the tracked fixtures agree with the unsplit check");
}

/// The examples and the test projects, from their generated exports: the proof's export with
/// everything outside the project's namespace public.
#[test]
#[ignore = "needs PICO_LEAN_EXPORTS, the exports tests/scripts/gen_exports.sh writes"]
fn every_cut_of_the_examples_and_test_projects_gives_the_split_statement() {
    let Some(exports) = exports() else {
        return;
    };
    let cases = [
        ("EX-quick-MyProof.ndjson", "Quick", "Quick.eq_chain"),
        (
            "EX-sum-list-reverse-MyProof.ndjson",
            "Bar",
            "Bar.sumList_reverse",
        ),
        ("T1-solution.ndjson", "Foo", "Foo.my_add_comm"),
        ("T1-altproof.ndjson", "Foo", "Foo.my_add_comm"),
        ("T1-posinductives.ndjson", "Foo", "Foo.my_add_comm"),
        ("T1-privinductive.ndjson", "Foo", "Foo.my_add_comm"),
        ("T2-solution.ndjson", "Bar", "Bar.sumList_reverse"),
        ("T2dup-solution.ndjson", "Bar", "Bar.sumList_reverse"),
    ];
    let mut tried = 0;
    for (file, namespace, target) in cases {
        let case = Case::new(&generated(&exports, file), &[namespace], target);
        let n = every_cut_agrees(file, &case);
        eprintln!("{file}: {} private units, {n} splits agree", case.units());
        tried += n;
    }
    assert!(tried > cases.len());
}

#[test]
fn the_table_of_a_real_export_estimates_what_each_leaf_loads() {
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let units = private_units(&case.guest_export, &case.tree).unwrap();
    let t = &case.built.table;
    assert_eq!(t.private.len(), units.len());
    for (position, unit) in units.iter().enumerate() {
        let row = &t.units[t.private[position] as usize];
        assert_eq!(row.name, unit.names[0]);
        assert_eq!(row.declarations as usize, unit.names.len());
        for name in &unit.names {
            assert_eq!(case.built.position_of[name], position);
        }
    }
    // The estimated export of each leaf of each two-leaf cut, against the export the pruner
    // really writes for it: within a fifth, and the leaves of one cut together load more than
    // the unsplit export, since the second loads interfaces the first establishes.
    let unsplit = stmt::encode_export(&case.guest_export).unwrap().len() as f64;
    for c in 1..case.units() {
        let leaves = cutter::leaves_at(t, &case.built.model, &case.budgets, &[c]);
        let mut total = 0.0;
        for leaf in &leaves {
            let input = LeafInput::build(
                &case.guest_export,
                &case.tree,
                &case.request,
                leaf.units.clone(),
                None,
            )
            .unwrap();
            let (real, estimated) = (input.export.len() as f64, leaf.estimate.export_bytes as f64);
            assert!(
                (estimated / real - 1.0).abs() < 0.2,
                "cut {c}, leaf {:?}: estimated {estimated}, real {real}",
                leaf.units
            );
            // The lists the aggregator will walk have the lengths the table predicts.
            let run = InProcess.run(&leaf.units, &input).unwrap();
            let Outcome::Accepted { checked, .. } = run else {
                panic!("cut {c}: a leaf was refused")
            };
            assert_eq!(checked.established.len() as u64, leaf.estimate.established);
            assert_eq!(checked.assumed.len() as u64, leaf.estimate.assumed);
            total += real;
        }
        assert!(total > unsplit, "cut {c}");
    }
}

#[test]
fn a_cut_from_budgets_is_checked_like_any_other() {
    let mut case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let want = case.split_statement().unwrap();
    // A cycle budget just above what loading the whole public environment costs: a few units
    // a leaf.
    let whole = cutter::estimate(
        &case.built.table,
        &case.built.model,
        &case.budgets,
        0..case.units(),
    );
    case.budgets.cycles = whole.cycles * 3 / 5;
    let leaves = cutter::cut(&case.built.table, &case.built.model, &case.budgets).unwrap();
    assert!(
        leaves.len() > 1 && leaves.len() < case.units(),
        "{}",
        leaves.len()
    );
    let split = check(&case.job(), leaves, &InProcess).unwrap();
    assert_eq!(split.statement.encode(), want);
    // The aggregator's estimate counts every entry of every list.
    let entries: usize = split
        .leaves
        .iter()
        .map(|l| l.checked.assumed.len() + l.checked.established.len())
        .sum();
    assert_eq!(split.aggregator().entries, entries as u64);
    assert_eq!(split.aggregator().leaves, split.leaves.len() as u64);
    assert_eq!(
        split.plan_json()["leaves"].as_array().unwrap().len(),
        split.leaves.len()
    );
}

#[test]
fn a_proof_that_unfolds_an_earlier_private_theorem_passes_one_run_and_is_refused_in_every_cut() {
    // `depth_zero` checks only while the proof of the private theorem `reach_zero` can be
    // unfolded. The single run unfolds it, as Lean's kernel does. In a leaf a checked theorem
    // counts as an axiom from then on, so the proof is refused however it is cut.
    let case = Case::new(&tracked("split", "Unfold"), &["Priv"], "Priv.target");
    assert!(case.unsplit().is_ok());
    for cut in 1..case.units() {
        let refused = case.split(&[cut], &InProcess).unwrap_err();
        assert!(
            refused.public.contains("did not pass"),
            "{}",
            refused.public
        );
        // The name is in the private part only.
        assert!(!refused.public.contains("depth_zero"));
        assert!(
            refused.private.unwrap().contains("Priv.depth_zero"),
            "cut {cut}"
        );
    }
    assert!(case.split(&[], &InProcess).is_err());
    // It is the proof the advice is for: the same check accepts it with theorems left as
    // theorems. A proof that is accepted needs no advice, and the question is not asked of it.
    let binary = stmt::encode_export(&case.guest_export).unwrap();
    assert!(stmt::passes_without_sealing(
        &case.request,
        &binary,
        &case.witness
    ));
}

/// What the leaves of a split load in all: their exports' declarations beside their own, and
/// the entries of their assumed lists.
fn loaded(case: &Case, split: &Checked) -> (u64, usize) {
    let public: u64 = split.leaves.iter().map(|l| l.estimate.public).sum();
    let assumed: usize = split.leaves.iter().map(|l| l.checked.assumed.len()).sum();
    let _ = case;
    (public, assumed)
}

#[test]
fn leaves_given_only_what_their_checks_look_up_give_the_split_statement() {
    // Every cut again, with every leaf reduced to what the profile saw its checks look up, the
    // target's statement apart. `every_cut_agrees` requires that no leaf had to be given its
    // whole reach: each reduced leaf passed its own check. And each reduced leaf is followed
    // declaration by declaration against the unsplit check.
    let (mut tried, mut followed) = (0, 0);
    let mut both = |name: &str, case: &Case| {
        tried += every_cut_agrees(name, case);
        followed += reduced_leaves_check_as_the_unsplit_run(name, case);
    };
    let chain = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target").by_lookups();
    both("Chain", &chain);
    for (file, target) in [("W", "Priv.w"), ("UnfoldDef", "Priv.target")] {
        let case = Case::new(&tracked("split", file), &["Priv"], target).by_lookups();
        both(file, &case);
    }
    for (file, target) in [
        ("staged_containers", "Staged.c"),
        ("staged_private_inductives", "Staged.t"),
    ] {
        let case = Case::all_private(&tracked("upstream", file), target).by_lookups();
        both(file, &case);
    }
    eprintln!(
        "{tried} splits with leaves given only what their checks look up; {followed} leaves \
         followed declaration by declaration"
    );

    // What it saves, one unit a leaf: fewer public declarations loaded, and assumed lists that
    // hold only what is used. The lists a leaf commits to are those of its reduced export.
    let whole = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let all: Vec<usize> = (1..whole.units()).collect();
    let by_reach = whole.split(&all, &InProcess).unwrap();
    let by_lookups = chain.split(&all, &InProcess).unwrap();
    let (reach, lookups) = (loaded(&whole, &by_reach), loaded(&chain, &by_lookups));
    eprintln!("Chain, one unit a leaf: {reach:?} by reach, {lookups:?} by lookups");
    assert!(
        lookups.0 < reach.0 && lookups.1 <= reach.1,
        "{reach:?} {lookups:?}"
    );
    for leaf in &by_lookups.leaves {
        assert_eq!(leaf.checked.assumed.len() as u64, leaf.estimate.assumed);
        assert!(!leaf.whole_reach);
    }
    assert_eq!(by_lookups.statement, by_reach.statement);
}

/// The same for the examples and the test projects, from their generated exports.
#[test]
#[ignore = "needs PICO_LEAN_EXPORTS, the exports tests/scripts/gen_exports.sh writes"]
fn leaves_of_the_examples_given_only_what_their_checks_look_up_give_the_unsplit_statement() {
    let Some(exports) = exports() else {
        return;
    };
    let (mut tried, mut followed) = (0, 0);
    for (file, namespace, target) in [
        ("EX-quick-MyProof.ndjson", "Quick", "Quick.eq_chain"),
        (
            "EX-sum-list-reverse-MyProof.ndjson",
            "Bar",
            "Bar.sumList_reverse",
        ),
        ("T1-solution.ndjson", "Foo", "Foo.my_add_comm"),
        ("T1-posinductives.ndjson", "Foo", "Foo.my_add_comm"),
        ("T1-privinductive.ndjson", "Foo", "Foo.my_add_comm"),
        ("T2-solution.ndjson", "Bar", "Bar.sumList_reverse"),
        ("T2dup-solution.ndjson", "Bar", "Bar.sumList_reverse"),
    ] {
        let case = Case::new(&generated(&exports, file), &[namespace], target).by_lookups();
        tried += every_cut_agrees(file, &case);
        followed += reduced_leaves_check_as_the_unsplit_run(file, &case);
    }
    eprintln!(
        "{tried} splits with leaves given only what their checks look up; {followed} leaves \
         followed declaration by declaration"
    );
    assert!(tried > 7 && followed > tried);
}

#[test]
fn a_reduced_leaf_holds_the_special_names_the_checker_reads_without_a_lookup() {
    // To the checker `""` is `String.ofList []` only while `Char.ofNat` and `List.cons` are
    // names of the export, and it looks neither up for the empty string. A leaf reduced to
    // its checks' lookups alone would lack them and refuse these proofs.
    let case = Case::new(&tracked("split", "Str"), &["Priv"], "Priv.target").by_lookups();
    assert_eq!(case.units(), 3);
    let (whole, accepted) = case.trace();
    assert!(accepted);
    let looked_up = |name: &str| whole.passed.iter().any(|(_, found)| found.contains(name));
    assert!(looked_up("String.ofList"));
    assert!(!looked_up("Char.ofNat") && !looked_up("List.cons"));
    // Every leaf of every cut holds both declarations all the same, and of what they reach
    // nothing it was not asked for: `Char.ofNat` is defined through `Char.ofNatAux`.
    for cuts in cuts_of(case.units()) {
        let mut bounds = vec![0];
        bounds.extend(&cuts);
        bounds.push(case.units());
        for w in bounds.windows(2) {
            let wanted = wanted(&case.job(), &(w[0]..w[1])).unwrap();
            let input = LeafInput::build(
                &case.guest_export,
                &case.tree,
                &case.request,
                w[0]..w[1],
                Some(&wanted),
            )
            .unwrap();
            let names = names_of(&input.export_ndjson);
            let holds = |name: &str| names.iter().any(|n| n == name);
            assert!(holds("Char.ofNat") && holds("List.cons"), "leaf {w:?}");
            assert!(!holds("Char.ofNatAux"), "leaf {w:?}");
        }
    }
    // So every reduced leaf passes, and checks each declaration as the unsplit run does.
    assert_eq!(every_cut_agrees("Str", &case), 4);
    assert!(reduced_leaves_check_as_the_unsplit_run("Str", &case) > 4);
}

#[test]
fn a_reduced_leaf_refuses_the_declaration_a_sealed_run_refuses() {
    // The same argument on a refusal. A run that seals refuses `depth_zero` (it needs the proof
    // of a checked theorem; the single run does not seal, and accepts it). A leaf that ends
    // with it, given only what that run's checks looked up, what the refused check had looked
    // up included, checks the declarations before it the same way and refuses the same one at
    // the same point.
    let case = Case::new(&tracked("split", "Unfold"), &["Priv"], "Priv.target");
    let (whole, accepted) = case.trace();
    assert!(!accepted);
    let failed = whole.refused.clone().expect("refused in a check").0;
    assert_eq!(failed, "Priv.depth_zero");
    let position = &case.built.position_of;
    let end = position[&failed] + 1;
    let looked: HashMap<&str, &BTreeSet<String>> = whole
        .passed
        .iter()
        .chain(&whole.refused)
        .map(|(name, found)| (name.as_str(), found))
        .collect();
    let wanted = |units: &Range<usize>| -> HashSet<Vec<u8>> {
        looked
            .iter()
            .filter(|(name, _)| units.contains(&position[**name]))
            .flat_map(|(_, found)| found.iter().map(|n| stmt::name_key_of_str(n)))
            .collect()
    };
    // One leaf, and every cut into two.
    for cut in 0..end {
        let bounds = if cut == 0 {
            vec![0, end]
        } else {
            vec![0, cut, end]
        };
        let (mut passed, mut refused) = (Vec::new(), None);
        for w in bounds.windows(2) {
            let units = w[0]..w[1];
            let (leaf, accepted) = case.trace_leaf(units.clone(), &wanted(&units));
            assert_eq!(accepted, units.end != end, "cut {cut}, leaf {units:?}");
            passed.extend(leaf.passed);
            if units.end == end {
                refused = leaf.refused;
            } else {
                assert_eq!(leaf.refused, None);
            }
        }
        assert_eq!(passed, whole.passed, "cut {cut}");
        assert_eq!(refused, whole.refused, "cut {cut}");
    }
}

#[test]
fn a_leaf_that_lacks_a_declaration_it_needs_is_refused_and_then_given_its_whole_reach() {
    let mut case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target").by_lookups();
    let want = case.split_statement().unwrap();
    let cut = case.units() / 2;
    // The table forgets everything the second leaf's checks look up: its reduced export holds
    // its own declarations and nothing else, and its check cannot pass.
    for position in cut..case.units() {
        let unit = case.built.table.private[position] as usize;
        case.built.table.units[unit].lookups.clear();
    }
    let alone = LeafInput::build(
        &case.guest_export,
        &case.tree,
        &case.request,
        cut..case.units(),
        wanted(&case.job(), &(cut..case.units())).as_ref(),
    )
    .unwrap();
    let run = InProcess.run(&(cut..case.units()), &alone).unwrap();
    assert!(
        matches!(run, Outcome::Refused { .. }),
        "the reduced leaf was not refused"
    );
    // The split notices and gives that leaf its whole reach; the other leaf stays reduced. The
    // run counts the leaf and names it: with the tool's own table this does not happen.
    let split = case.split(&[cut], &InProcess).unwrap();
    assert_eq!(split.statement.encode(), want);
    assert!(!split.leaves[0].whole_reach && split.leaves[1].whole_reach);
    assert_eq!(split.refused_when_reduced(), [2]);
    assert_eq!(
        split.reduction_summary(),
        "1 of 2 leaf input(s) reduced to what their checks look up; 1 refused when reduced \
         (leaf 2) and checked with everything their declarations reach instead. The proof is \
         checked all the same: such a leaf only loads more than it needs"
    );
    let plan = split.plan_json();
    assert_eq!(plan["leaves_refused_when_reduced"], 1);
    assert_eq!(plan["leaves"][1]["refused_when_reduced"], true);
    assert_eq!(plan["leaves"][0]["refused_when_reduced"], false);
    assert_eq!(plan["leaves"][1]["given_its_whole_reach"], true);
    assert_eq!(plan["leaves"][0]["given_its_whole_reach"], false);
    // Without the damage: every leaf reduced, none refused.
    let sound = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target").by_lookups();
    let split = sound.split(&[cut], &InProcess).unwrap();
    assert_eq!(
        split.reduction_summary(),
        "2 of 2 leaf input(s) reduced to what their checks look up; 0 refused when reduced"
    );
    assert_eq!(split.plan_json()["leaves_refused_when_reduced"], 0);
}

/// Runs a leaf's check, but lets an input that holds everything its units reach run out of
/// heap when the leaf has more than `most` units.
struct WholeOverHeap<'a> {
    case: &'a Case,
    most: usize,
}

impl Runner for WholeOverHeap<'_> {
    fn run(&self, units: &Range<usize>, input: &LeafInput) -> anyhow::Result<Outcome> {
        let c = self.case;
        let whole = LeafInput::build(&c.guest_export, &c.tree, &c.request, units.clone(), None)?;
        if units.len() > self.most && input.export.len() == whole.export.len() {
            return Ok(Outcome::OutOfHeap { at: None });
        }
        InProcess.run(units, input)
    }
}

#[test]
fn a_leaf_whose_whole_reach_is_over_the_heap_is_cut_and_not_refused() {
    // Every reduced input lacks what its checks need (the table has forgotten the lookups),
    // so every leaf is refused when reduced and tried with its whole reach. With its whole
    // reach a leaf of more than two units is over the heap.
    let mut case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target").by_lookups();
    let want = case.split_statement().unwrap();
    for unit in &mut case.built.table.units {
        unit.lookups.clear();
    }
    let runner = WholeOverHeap {
        case: &case,
        most: 2,
    };
    // The proof is not refused: the one leaf is cut until every part fits, and each part is
    // checked with its whole reach.
    let split = case.split(&[], &runner).unwrap();
    assert_eq!(split.statement.encode(), want);
    assert!(split.leaves.len() >= case.units().div_ceil(2));
    assert!(split.leaves.iter().all(|l| l.units.len() <= 2));
    assert!(split
        .notes
        .iter()
        .all(|note| note.contains("ran out of guest heap")));
    assert!(!split.notes.is_empty());
    // A leaf that holds one unit and nothing else needs no fallback.
    let fell_back = split.refused_when_reduced();
    assert!(!fell_back.is_empty());
    for (i, leaf) in split.leaves.iter().enumerate() {
        assert!(
            leaf.units.len() == 1 || fell_back.contains(&(i + 1)),
            "leaf {i}"
        );
    }
}

#[test]
fn a_plan_is_not_made_over_leaf_proofs() {
    let out = std::env::temp_dir().join(format!("pico-lean-replan-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&out);
    let dir = out.join("private/split");
    // No directory, an empty one, and leaves that were checked but not proved: cleared.
    refuse_over_leaf_proofs(&dir).unwrap();
    clear(&dir).unwrap();
    let leaf = dir.join("leaf-000000-000002");
    std::fs::create_dir_all(&leaf).unwrap();
    std::fs::write(leaf.join("record.bin"), b"r").unwrap();
    // A proof file that belongs to no leaf does not count.
    std::fs::write(dir.join(crate::splitprove::ROOT), b"p").unwrap();
    std::fs::create_dir_all(dir.join("other")).unwrap();
    std::fs::write(dir.join("other").join(crate::splitprove::ROOT), b"p").unwrap();
    refuse_over_leaf_proofs(&dir).unwrap();
    clear(&dir).unwrap();
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0);
    // A `prove` that plans nothing removes an earlier run's split, directory and all; where
    // there is none, nothing is done.
    std::fs::write(dir.join(PLAN), b"{}").unwrap();
    forget(&dir).unwrap();
    assert!(!dir.exists());
    forget(&dir).unwrap();
    clear(&dir).unwrap();
    // The new directory is its owner's alone.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = std::fs::metadata(&dir).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o700);
    }
    // One leaf with its proof: refused, with the two ways on, and nothing is removed.
    for name in ["leaf-000000-000002", "leaf-000002-000005"] {
        std::fs::create_dir_all(dir.join(name)).unwrap();
    }
    let proof = dir.join("leaf-000002-000005").join(crate::splitprove::ROOT);
    std::fs::write(&proof, b"p").unwrap();
    for refused in [refuse_over_leaf_proofs(&dir), clear(&dir), forget(&dir)] {
        let message = refused.unwrap_err().to_string();
        assert!(message.contains("the proof of 1 leaf(s)"), "{message}");
        assert!(
            message.contains(&format!("`pico-lean prove-leaf {}`", out.display())),
            "{message}"
        );
        assert!(
            message.contains(&format!("give another --out or remove `{}`", dir.display())),
            "{message}"
        );
    }
    assert!(proof.is_file() && dir.join("leaf-000000-000002").is_dir());
    // Removing the directory is how one starts over.
    std::fs::remove_dir_all(&dir).unwrap();
    clear(&dir).unwrap();
    std::fs::remove_dir_all(&out).unwrap();
}

/// Runs every leaf's check, and keeps the most leaves it was running at one time.
#[derive(Default)]
struct Watches {
    running: std::sync::atomic::AtomicUsize,
    most: std::sync::atomic::AtomicUsize,
}

impl Runner for Watches {
    fn run(&self, units: &Range<usize>, input: &LeafInput) -> anyhow::Result<Outcome> {
        use std::sync::atomic::Ordering::SeqCst;
        let now = self.running.fetch_add(1, SeqCst) + 1;
        self.most.fetch_max(now, SeqCst);
        // Long enough for every thread there is to have taken a leaf.
        std::thread::sleep(std::time::Duration::from_millis(100));
        let outcome = InProcess.run(units, input);
        self.running.fetch_sub(1, SeqCst);
        outcome
    }
}

#[test]
fn leaves_are_prepared_a_bounded_number_at_a_time() {
    use std::fmt::Write;
    let mut ndjson = String::from(
        "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"0\",\"version\":\"4.36.0\"}}}\n\
         {\"il\":1,\"succ\":0}\n\
         {\"ie\":0,\"sort\":0}\n\
         {\"ie\":1,\"sort\":1}\n\
         {\"bvar\":0,\"ie\":2}\n\
         {\"bvar\":1,\"ie\":3}\n\
         {\"in\":1,\"str\":{\"pre\":0,\"str\":\"d1\"}}\n\
         {\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":1,\"type\":2},\"ie\":4}\n\
         {\"forallE\":{\"binderInfo\":\"default\",\"body\":4,\"name\":1,\"type\":0},\"ie\":5}\n\
         {\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":2,\"name\":1,\"type\":2}}\n\
         {\"ie\":7,\"lam\":{\"binderInfo\":\"default\",\"body\":6,\"name\":1,\"type\":0}}\n",
    );
    for i in 1..=70 {
        if i > 1 {
            writeln!(ndjson, r#"{{"in":{i},"str":{{"pre":0,"str":"d{i}"}}}}"#).unwrap();
        }
        if i < 70 {
            writeln!(
                ndjson,
                r#"{{"def":{{"all":[{i}],"hints":"abbrev","levelParams":[],"name":{i},"safety":"safe","type":1,"value":0}}}}"#
            )
            .unwrap();
        } else {
            writeln!(
                ndjson,
                r#"{{"thm":{{"all":[{i}],"levelParams":[],"name":{i},"type":5,"value":7}}}}"#
            )
            .unwrap();
        }
    }
    let case = Case::all_private(ndjson.as_bytes(), "d70");
    let want = case.split_statement().unwrap();
    let all: Vec<usize> = (1..case.units()).collect();
    assert!(case.units() > 2 * MOST_LEAVES_AT_ONCE);
    let most = |jobs: usize| {
        let leaves = cutter::leaves_at(&case.built.table, &case.built.model, &case.budgets, &all);
        let (job, runner) = (Job { jobs, ..case.job() }, Watches::default());
        let split = check(&job, leaves, &runner).unwrap();
        assert_eq!(split.statement.encode(), want);
        runner.most.into_inner()
    };
    // As many as asked for, up to the bound: 64 threads do not check 64 leaves at once.
    assert_eq!(most(1), 1);
    assert_eq!(most(3), 3);
    assert_eq!(most(64), MOST_LEAVES_AT_ONCE);
    // And the terminal is told the number that are in work, not the number asked for.
    let line = |jobs| checks_line(69, jobs, true, Path::new("out/private/split"));
    let expected_cap = format!("69 leaf run(s), {MOST_LEAVES_AT_ONCE} at a time, then");
    assert!(line(64).contains(&expected_cap), "{}", line(64));
    assert!(
        line(3).contains("69 leaf run(s), 3 at a time, then"),
        "{}",
        line(3)
    );
}

/// Refuses every leaf, and counts the leaves it was given.
struct RefusesAll(std::sync::atomic::AtomicUsize);

impl Runner for RefusesAll {
    fn run(&self, _units: &Range<usize>, _input: &LeafInput) -> anyhow::Result<Outcome> {
        self.0.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Ok(Outcome::Refused {
            at: None,
            why: "refused".into(),
        })
    }
}

#[test]
fn no_leaf_is_started_after_one_has_ended_the_run() {
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let all: Vec<usize> = (1..case.units()).collect();
    let leaves = cutter::leaves_at(&case.built.table, &case.built.model, &case.budgets, &all);
    assert!(leaves.len() > 4);
    // One leaf at a time: the first is refused, and the others are never run.
    let job = Job {
        jobs: 1,
        ..case.job()
    };
    let runner = RefusesAll(Default::default());
    let refused = check(&job, leaves, &runner).unwrap_err();
    assert!(
        refused.public.contains("the check of leaf 1 of"),
        "{}",
        refused.public
    );
    assert_eq!(runner.0.into_inner(), 1);
}

#[test]
fn a_split_run_holds_the_statement_to_the_challenges_twice() {
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let profile = case.profile();
    let expected = stmt::PublicStatement::decode(&profile.statement).unwrap();
    assert_eq!(profile.statement, case.unsplit().unwrap());
    let binary_len = stmt::encode_export(&case.guest_export).unwrap().len() as u64;
    let tmp = tempfile::tempdir().unwrap();
    // A run from the profile on, cut in two, the leaves checked in this process.
    let run = |name: &str, expected: &PublicStatement, profile: &Profile, runner: &dyn Runner| {
        let dir = tmp.path().join(name);
        std::fs::create_dir_all(&dir).unwrap();
        let args = RunArgs {
            dir: &dir,
            export_bin: Path::new("unused"),
            request_bin: Path::new("unused"),
            witness_bin: Path::new("unused"),
            guest_export: &case.guest_export,
            binary_len,
            tree: &case.tree,
            request: &case.request,
            expected,
            guest_heap: 1 << 31,
            enforce_heap: false,
            cycles: None,
            heap_mib: None,
            chunk_log2: 23,
            limit: std::time::Duration::from_secs(60),
            jobs: 2,
            by_lookups: true,
            counter: None,
            on_counting_start: None,
            on_ready_leaf: None,
            cuts: Some(vec![case.units() / 2]),
            corrupt_leaf: None,
            row_limit: None,
        };
        let stored = |file: &str| dir.join(file).is_file();
        let result = run_profiled(&args, profile, runner);
        (
            result,
            stored(PLAN) || stored(STATEMENT) || stored(AGG_REQUEST),
        )
    };
    // The honest run: accepted with the Challenge's statement, and stored.
    let (accepted, stored) = run("honest", &expected, &profile, &InProcess);
    assert_eq!(
        accepted.unwrap().statement,
        expected.clone().with_split_checker()
    );
    assert!(stored);
    // The Challenge states something else than the proof proves. The unsplit check's
    // statement is not the Challenge's: refused before any leaf is checked.
    let mut other = expected.clone();
    other.statement_digest[0] ^= 1;
    let watched = Watches::default();
    let (refused, stored) = run("other", &other, &profile, &watched);
    let message = refused.unwrap_err().to_string();
    assert!(
        message.starts_with("the native check accepted the proof, but for a different statement"),
        "{message}"
    );
    assert_eq!(watched.most.into_inner(), 0);
    assert!(!stored);
    // Had that first comparison been satisfied (here by a profile that claims the other
    // statement), the leaves and the aggregator, which commit the proof's own statement, are
    // held to the Challenge's as well, and nothing of the split is stored.
    let claimed = Profile {
        statement: other.encode(),
        ..profile.clone()
    };
    let (refused, stored) = run("claimed", &other, &claimed, &InProcess);
    let message = refused.unwrap_err().to_string();
    assert!(
        message.starts_with("the leaves and the aggregator accept the proof, but for a different"),
        "{message}"
    );
    assert!(!stored);
}

/// Changes a leaf's input before its check runs: what a dishonest host would send.
struct Tamper<F>(F);

impl<F: Fn(&Range<usize>, &mut LeafInput) + Sync> Runner for Tamper<F> {
    fn run(&self, units: &Range<usize>, input: &LeafInput) -> anyhow::Result<Outcome> {
        let mut input = input.clone();
        (self.0)(units, &mut input);
        InProcess.run(units, &input)
    }
}

fn rewrite_witness(input: &mut LeafInput, change: impl FnOnce(&mut stmt::LeafWitness)) {
    let mut w = stmt::decode_leaf_witness(&input.witness).unwrap();
    change(&mut w);
    input.witness = stmt::encode_leaf_witness(&w);
}

#[test]
fn a_tampered_leaf_input_is_refused_by_the_leaf_check() {
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let cut = case.units() / 2;
    // The host does not look at the input it sends: only the leaf's check can refuse it.
    let bad_path = Tamper(|units: &Range<usize>, input: &mut LeafInput| {
        if units.start == cut {
            rewrite_witness(input, |w| w.public[0].1.siblings[0][0] ^= 1);
        }
    });
    let refused = case.split(&[cut], &bad_path).unwrap_err();
    assert!(
        refused.public.contains("leaf 2 of 2 did not pass"),
        "{}",
        refused.public
    );
    let why = refused.private.unwrap();
    assert!(why.contains("not a loadable public unit"), "{why}");

    // A witness with a byte too many.
    let trailing = Tamper(|units: &Range<usize>, input: &mut LeafInput| {
        if units.start == 0 {
            input.witness.push(0);
        }
    });
    let refused = case.split(&[cut], &trailing).unwrap_err();
    assert!(
        refused.public.contains("leaf 1 of 2 did not pass"),
        "{}",
        refused.public
    );
    assert!(refused.private.unwrap().contains("trailing bytes"));

    // An established declaration with no witness entry at all.
    let dropped = Tamper(|units: &Range<usize>, input: &mut LeafInput| {
        if units.start == cut {
            rewrite_witness(input, |w| {
                w.established.pop();
            });
        }
    });
    let refused = case.split(&[cut], &dropped).unwrap_err();
    assert!(refused.private.unwrap().contains("missing witness entry"));
}

#[test]
fn a_declaration_passed_off_as_assumed_is_refused_by_the_aggregator() {
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let units = private_units(&case.guest_export, &case.tree).unwrap();
    let target = case.built.position_of["Priv.target"];
    // A unit of one declaration that is not the target, with a leaf starting at it.
    let cut = (1..case.units() - 1)
        .find(|&p| units[p].keys.len() == 1 && p != target)
        .unwrap();
    let key = units[cut].keys[0].clone();
    // The second leaf is told that its first declaration is assumed. Its check passes: it
    // checks one declaration less and lists that one as assumed.
    let passed_off = Tamper(move |units: &Range<usize>, input: &mut LeafInput| {
        if units.start == cut {
            rewrite_witness(input, |w| {
                let at = w.established.iter().position(|(k, _)| *k == key).unwrap();
                let (k, _) = w.established.remove(at);
                w.assumed.push(k);
            });
        }
    });
    let refused = case.split(&[cut], &passed_off).unwrap_err();
    assert_eq!(refused.public, "the aggregator refuses the leaves");
    // No leaf established it, so the aggregator's map does not hold it.
    let why = refused.private.unwrap();
    assert!(why.contains("assum"), "{why}");
}

#[test]
fn the_aggregator_and_the_claims_refuse_lists_and_orders_no_leaf_run_gave() {
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let cut = case.units() / 2;
    let split = case.split(&[cut], &InProcess).unwrap();
    let checked: Vec<LeafChecked> = split.leaves.iter().map(|l| l.checked.clone()).collect();
    assert_eq!(
        aggregate(&split.request, &checked).unwrap(),
        split.statement
    );
    assert!(!checked[1].assumed.is_empty());

    // An assumed entry left out of the list handed to the aggregator: its walk passes, and the
    // record it claims is not the one the leaf run committed.
    let mut request = split.request.clone();
    request.leaves[1].assumed.pop();
    let refused = aggregate(&request, &checked).unwrap_err();
    assert!(
        refused.public.contains("no leaf run returned"),
        "{}",
        refused.public
    );

    // The leaves in the other order: the first one walked assumes what nobody established yet.
    let mut request = split.request.clone();
    request.leaves.swap(0, 1);
    let swapped = [checked[1].clone(), checked[0].clone()];
    let refused = aggregate(&request, &swapped).unwrap_err();
    assert_eq!(refused.public, "the aggregator refuses the leaves");

    // The leaf that establishes the target left out.
    let target = split
        .leaves
        .iter()
        .position(|l| l.checked.record.target.is_some())
        .unwrap();
    let mut request = split.request.clone();
    request.leaves.remove(target);
    let mut rest = checked.clone();
    rest.remove(target);
    assert!(aggregate(&request, &rest).is_err());

    // Another salt than the leaf committed.
    let mut request = split.request.clone();
    request.leaves[0].salt[0] ^= 1;
    let refused = aggregate(&request, &checked).unwrap_err();
    assert!(refused.public.contains("no leaf run returned"));
}

/// Reports a leaf of more than `self.0` units as out of heap.
struct HeapFor(usize);

impl Runner for HeapFor {
    fn run(&self, units: &Range<usize>, input: &LeafInput) -> anyhow::Result<Outcome> {
        if units.len() > self.0 {
            return Ok(Outcome::OutOfHeap { at: None });
        }
        InProcess.run(units, input)
    }
}

#[test]
fn a_declaration_estimated_over_the_heap_is_run_and_not_refused() {
    // Every unit is estimated over the leaf guest's whole heap. An estimate refuses nothing:
    // each unit gets a leaf of its own, and the leaves' checks, which pass, decide.
    let mut case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let want = case.split_statement().unwrap();
    (case.budgets.heap, case.budgets.heap_alone) = (1, 1);
    let leaves = cutter::cut(&case.built.table, &case.built.model, &case.budgets).unwrap();
    assert_eq!(leaves.len(), case.units());
    assert!(leaves
        .iter()
        .all(|l| l.estimate.heap > case.budgets.heap_alone));
    let split = check(&case.job(), leaves, &InProcess).unwrap();
    assert_eq!(split.statement.encode(), want);
    assert_eq!(split.leaves.len(), case.units());
}

#[test]
fn a_leaf_over_the_heap_is_cut_again_and_a_declaration_over_it_alone_is_refused() {
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let want = case.split_statement().unwrap();
    let split = case.split(&[], &HeapFor(3)).unwrap();
    assert_eq!(split.statement.encode(), want);
    assert!(split.leaves.iter().all(|l| l.units.len() <= 3));
    assert!(split.leaves.len() >= case.units().div_ceil(3));
    assert!(split
        .notes
        .iter()
        .all(|n| n.contains("ran out of guest heap")));
    assert!(!split.notes.is_empty());
    // Consecutive and complete.
    let mut at = 0;
    for l in &split.leaves {
        assert_eq!(l.units.start, at);
        at = l.units.end;
    }
    assert_eq!(at, case.units());

    let refused = case.split(&[], &HeapFor(0)).unwrap_err();
    assert!(refused
        .public
        .contains("one private declaration alone needs more"));
    let name = refused.private.unwrap();
    assert!(name.contains("Priv."), "{name}");
    assert!(!refused.public.contains("Priv."));
    // The declaration is kept by itself for the prompt, which is a private file.
    assert!(name.ends_with(refused.alone.as_deref().unwrap()));
}

/// Reports every leaf as measured at 100 MB requested per unit, 25 MB of it while loading.
struct Measures;

impl Runner for Measures {
    fn run(&self, units: &Range<usize>, input: &LeafInput) -> anyhow::Result<Outcome> {
        Ok(match InProcess.run(units, input)? {
            Outcome::Accepted { checked, .. } => Outcome::Accepted {
                checked,
                measured: Some(precheck::Estimate {
                    heap_peak: 0,
                    bytes: units.len() as u64 * 100_000_000,
                    load_bytes: 25_000_000,
                    ..precheck::Estimate::default()
                }),
            },
            other => other,
        })
    }
}

#[test]
fn a_leaf_measured_over_the_row_limit_is_cut_again() {
    let mut case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let want = case.split_statement().unwrap();
    // A limit that a leaf of one unit meets as measured (its checks request 75 MB, and its
    // export is a few kilobytes) and a leaf of two (175 MB) does not.
    let model = case.built.model;
    let between = model.cycles(20_000, 125_000_000, 0);
    case.budgets.row_limit = model.rows.estimate(between, 0, 23).high;
    let split = case.split(&[], &Measures).unwrap();
    assert_eq!(split.statement.encode(), want);
    assert_eq!(split.leaves.len(), case.units());
    assert!(split
        .leaves
        .iter()
        .all(|l| l.measured.unwrap().rows.high <= case.budgets.row_limit));
    // What the terminal is shown is what was measured.
    let costs = split.costs();
    assert!(costs
        .iter()
        .all(|c| c.cycles == model.cycles(c.export_bytes, 75_000_000, 0)));
    assert!(costs
        .iter()
        .all(|c| c.loading == model.loading(c.export_bytes) && c.export_bytes < 20_000));
    // An estimate refuses nothing: under a limit below what one unit is estimated at, every
    // unit still ends in a leaf of its own.
    case.budgets.row_limit = 1;
    let split = case.split(&[], &Measures).unwrap();
    assert_eq!(split.leaves.len(), case.units());
    assert!(split.emulated_lines(1).is_empty());
}

/// Stands for the emulator: every leaf takes 1,000 units of global rows per unit it holds and
/// a million cycles, and the counter keeps what it was asked.
struct Counts(Mutex<Vec<(Range<usize>, Vec<u8>)>>);

impl Counter for Counts {
    fn count(&self, units: &Range<usize>, record: &[u8]) -> anyhow::Result<Counted> {
        self.0
            .lock()
            .unwrap()
            .push((units.clone(), record.to_vec()));
        Ok(Counted {
            cycles: 1_000_000,
            chunks: 1,
            rows: 1_000 * units.len() as u64,
            tier: pico_vm::emulator::riscv::record::GpuMemoryTier::Tier24GB,
        })
    }
}

#[test]
fn the_emulators_count_decides_a_cut_and_a_refusal() {
    let mut case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let want = case.split_statement().unwrap();
    let n = case.units();
    let counts = Counts(Mutex::new(Vec::new()));
    let split_with = |case: &Case, counts: &Counts| {
        let leaves = cutter::leaves_at(&case.built.table, &case.built.model, &case.budgets, &[]);
        let job = Job {
            counter: Some(counts),
            ..case.job()
        };
        check(&job, leaves, &InProcess)
    };
    // A limit three units of a leaf meet and four do not. The estimate says nothing here (no
    // budget binds, nothing was measured): the count alone cuts the one leaf until every leaf
    // is within the limit.
    case.budgets.row_limit = 3_000;
    let split = split_with(&case, &counts).unwrap();
    assert_eq!(split.statement.encode(), want);
    assert!(split.leaves.len() >= n.div_ceil(3) && split.leaves.len() < n);
    for leaf in &split.leaves {
        let counted = leaf.counted.unwrap();
        assert_eq!(counted.rows, 1_000 * leaf.units.len() as u64);
        assert!(counted.rows <= 3_000);
    }
    assert!(!split.notes.is_empty());
    assert!(split
        .notes
        .iter()
        .all(|note| note.contains("in the emulator and was cut in two")));
    // The counter was given each leaf's record as the native check returned it, the leaves
    // that were cut again included.
    let asked = counts.0.lock().unwrap().clone();
    assert!(asked.len() > split.leaves.len());
    for leaf in &split.leaves {
        let record = leaf.checked.record.encode().to_vec();
        assert!(asked.contains(&(leaf.units.clone(), record)));
    }
    // What the terminal is shown: a line per leaf, the highest share, the cycles against the
    // prediction, and no name.
    let lines = split.emulated_lines(3_000);
    assert_eq!(lines.len(), split.leaves.len() + 2);
    assert_eq!(
        lines[0],
        format!(
            "leaf guests run in the emulator (no proof): {0} of {0}",
            split.leaves.len()
        )
    );
    let first = split.leaves[0].units.len() as u64;
    assert_eq!(
        lines[1],
        format!(
            "  leaf 1: 1.0M cycles in 1 chunk(s), global rows {} of 3000 ({})",
            1_000 * first,
            rows::percent(1_000 * first, 3_000)
        )
    );
    let last = lines.last().unwrap();
    assert!(
        last.starts_with("  the most global rows of a leaf: 100% of the limit; cycles from "),
        "{last}"
    );
    assert!(lines.iter().all(|line| !line.contains("Priv")));
    let plan = split.plan_json();
    assert_eq!(plan["leaves"][0]["emulated"]["global_rows"], 1_000 * first);
    // With the memory tier the count was taken for.
    assert_eq!(plan["leaves"][0]["emulated"]["gpu_mem"], 24);
    // One unit alone over the limit: refused on the count, with its name in the private part.
    case.budgets.row_limit = 999;
    let refused = split_with(&case, &Counts(Mutex::new(Vec::new()))).unwrap_err();
    assert!(
        refused
            .public
            .contains("1000 units of global rows in the emulator")
            && refused.public.contains("no cut helps"),
        "{}",
        refused.public
    );
    assert!(!refused.public.contains("Priv."));
    assert!(refused.alone.as_deref().unwrap().contains("Priv."));
    assert!(refused.private.unwrap().contains("Priv."));
}

/// A counter whose guest does not end as the native check did.
struct Disagrees;

impl Counter for Disagrees {
    fn count(&self, _: &Range<usize>, _: &[u8]) -> anyhow::Result<Counted> {
        anyhow::bail!("the leaf guest committed other bytes than the record of the native check")
    }
}

#[test]
fn a_leaf_whose_guest_disagrees_with_its_native_check_ends_the_run() {
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let leaves = cutter::leaves_at(&case.built.table, &case.built.model, &case.budgets, &[3]);
    let job = Job {
        counter: Some(&Disagrees),
        ..case.job()
    };
    let refused = check(&job, leaves, &InProcess).unwrap_err();
    assert!(
        refused.public.contains("did not end as that check did"),
        "{}",
        refused.public
    );
    assert!(refused.private.unwrap().contains("committed other bytes"));
}

/// The plan the cutter gives for an input profiled elsewhere, without running its leaves: for
/// looking at inputs too large to check in a test.
///
/// `PICO_LEAN_PLAN_DIR` holds the unsplit guest input as `prove` leaves it in `private/`
/// (`guest-export.ndjson`, `guest-export.bin`, `request.bin`, `witness.bin`) and `profile.txt`
/// with `profile.txt.lookups`, which
/// `pico-lean __profile guest-export.bin request.bin witness.bin profile.txt` writes.
///
/// - `PICO_LEAN_PLAN_CYCLES`: a cycle budget for a leaf (default: none),
///   `PICO_LEAN_PLAN_MARGIN`: the margin under the row limit, in percent (default: the tool's),
///   and `PICO_LEAN_PLAN_ROWS_HIGH`: the high end of the row estimate, in units per million
///   predicted cycles (default: the tool's).
/// - `PICO_LEAN_PLAN_LOAD=reach`: give a leaf everything its units reach, not only what its
///   checks look up.
/// - `PICO_LEAN_PLAN_CUTS`: a file of lines `<first> <end>` in declaration indices of the
///   export; the leaves are those and not the cutter's.
/// - `PICO_LEAN_PLAN_RUN`: leaves to build and check natively, as indices or `first`, `middle`,
///   `last`, separated by commas, or `all`. Needs `env.bin` in the directory (the public
///   environment, as `prove` caches it) and `PICO_LEAN_BIN`, a `pico-lean` of this checkout to
///   run as the child. Each leaf is also followed in this process: its check of every
///   declaration must return having looked up what the profile run's check looked up. With
///   `PICO_LEAN_PLAN_REACH=1` each is run once more with everything its units reach. With
///   `PICO_LEAN_PLAN_EMULATE=<counters>` the leaf guest is run in the emulator on each input,
///   for its true cycles and its exact global row count.
#[test]
#[ignore = "a tool, not a test: it plans the input in PICO_LEAN_PLAN_DIR"]
fn plan_of_a_profiled_input() {
    use crate::prove::millions;
    let var = |name: &str| std::env::var(name).ok();
    // Run with the other ignored tests, there is nothing to plan and nothing to hold.
    let Some(dir) = var("PICO_LEAN_PLAN_DIR") else {
        eprintln!("nothing planned: PICO_LEAN_PLAN_DIR is not set");
        return;
    };
    let dir = PathBuf::from(dir);
    let read = |name: &str| std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
    let guest_export = read("guest-export.ndjson");
    let binary_len = std::fs::metadata(dir.join("guest-export.bin"))
        .unwrap()
        .len();
    let request = stmt::decode_request(&read("request.bin")).unwrap();
    let profile = Profile::read(&dir.join("profile.txt")).unwrap();
    // The private units, in checked order: those the witness lists as private.
    let witness = stmt::decode_witness(&read("witness.bin")).unwrap();
    let listed: std::collections::HashSet<&[u8]> =
        witness.private.iter().map(|(k, _)| k.as_slice()).collect();
    let a = stmt::canon::Analysis::new(&stmt::parse_export(&guest_export).unwrap()).unwrap();
    let mut units: Vec<(usize, usize)> = a
        .units
        .iter()
        .map(|&(s, e, _)| (s, e))
        .filter(|&(s, _)| listed.contains(a.keys[s].as_slice()))
        .collect();
    units.sort_unstable();
    let private = units
        .iter()
        .map(|&(s, e)| stmt::pubenv::PrivateUnit {
            names: a.names[s..e].to_vec(),
            keys: a.keys[s..e].to_vec(),
        })
        .collect();
    let by_lookups = var("PICO_LEAN_PLAN_LOAD").as_deref() != Some("reach");
    let built = table::build(
        &guest_export,
        binary_len,
        private,
        &profile,
        &request.target,
        by_lookups,
    )
    .unwrap();
    // The high end of the row estimate, in units per million predicted cycles, when the
    // input's own density is known from a counted leaf.
    let mut model = built.model;
    if let Some(high) = var("PICO_LEAN_PLAN_ROWS_HIGH") {
        model.rows.per_million_cycles.1 = high.parse().unwrap();
    }
    let (t, m) = (&built.table, &model);

    let elf = format!(
        "{}/../guest/elf/pico-lean-guest.elf",
        env!("CARGO_MANIFEST_DIR")
    );
    let guest_heap = crate::heapsim::guest_heap_bytes(&std::fs::read(elf).unwrap()).unwrap();
    let b = Budgets {
        cycles: var("PICO_LEAN_PLAN_CYCLES").map_or(u64::MAX, |c| c.parse().unwrap()),
        heap: guest_heap / 100 * cutter::DEFAULT_LEAF_HEAP_PERCENT,
        heap_alone: guest_heap,
        row_limit: rows::LIMIT,
        row_margin_percent: var("PICO_LEAN_PLAN_MARGIN")
            .map_or(cutter::ROW_MARGIN_PERCENT, |c| c.parse().unwrap()),
        chunk_log2: 23,
    };
    println!(
        "{} private declarations in {} units, {} public; export {} bytes; a leaf is given {}",
        built.position_of.len(),
        t.private.len(),
        a.keys.len() - built.position_of.len(),
        binary_len,
        if t.by_lookups {
            "what its checks look up"
        } else {
            "everything its units reach"
        }
    );
    println!(
        "in one run: guest heap {} MiB; about {} cycles, {} of it loading",
        profile.heap_peak >> 20,
        millions(m.cycles(
            binary_len,
            profile.bytes - profile.ready.bytes,
            profile.requests - profile.ready.requests
        )),
        millions(m.loading(binary_len))
    );
    let leaves = match var("PICO_LEAN_PLAN_CUTS") {
        None => cutter::cut(t, m, &b).unwrap_or_else(|r| panic!("{}", r.public_message())),
        Some(file) => {
            // A leaf starts at the unit that holds the declaration index named first.
            let position = |declaration: usize| built.position_of[&a.names[declaration]];
            let cuts: Vec<usize> = std::fs::read_to_string(file)
                .unwrap()
                .lines()
                .skip(1)
                .map(|l| position(l.split_whitespace().next().unwrap().parse().unwrap()))
                .collect();
            cutter::leaves_at(t, m, &b, &cuts)
        }
    };
    let estimates: Vec<LeafEstimate> = leaves.iter().map(|l| l.estimate).collect();
    let entries: u64 = estimates.iter().map(|e| e.established + e.assumed).sum();
    let agg = cutter::aggregator_estimate(estimates.len() as u64, entries);
    let units: Vec<usize> = leaves.iter().map(|l| l.units.len()).collect();
    let listed = cutter::Listed {
        units: &units,
        counted: false,
    };
    for line in cutter::describe("split plan", &estimates, listed, &agg, &b) {
        println!("{line}");
    }
    let sum = |f: fn(&LeafEstimate) -> u64| estimates.iter().map(f).sum::<u64>();
    println!(
        "lists: {} established and {} assumed declarations; {} public declarations loaded in all",
        sum(|e| e.established),
        sum(|e| e.assumed),
        sum(|e| e.public)
    );
    println!(
        "largest leaf {} cycles; heap {} to {} MiB; exports {} bytes in all",
        millions(estimates.iter().map(|e| e.cycles).max().unwrap()),
        estimates.iter().map(|e| e.heap).min().unwrap() >> 20,
        estimates.iter().map(|e| e.heap).max().unwrap() >> 20,
        sum(|e| e.export_bytes)
    );
    println!("leaf\tunits\testablished\tassumed\tpublic\texport_bytes\tcycles\tloading\theap");
    for (i, l) in leaves.iter().enumerate() {
        let e = &l.estimate;
        println!(
            "{i}\t{}-{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            l.units.start,
            l.units.end,
            e.established,
            e.assumed,
            e.public,
            e.export_bytes,
            e.cycles,
            e.loading,
            e.heap
        );
    }

    // Build and check the leaves asked for, each as planned and, where the plan gives a leaf
    // only what its checks look up, once more with everything its units reach.
    let Some(run) = var("PICO_LEAN_PLAN_RUN") else {
        return;
    };
    let tree = if dir.join("env.bin").is_file() {
        crate::public::PublicEnv::decode_bin(&read("env.bin"))
            .unwrap()
            .tree()
            .unwrap()
    } else {
        #[derive(serde::Deserialize)]
        struct LegacyCache {
            leaves: Vec<(String, String, String, bool)>,
        }
        let env: LegacyCache = serde_json::from_slice(&read("env.json")).unwrap();
        PublicEnvTree::new(
            env.leaves
                .into_iter()
                .map(|(name, key, digest, axioms_ok)| EnvLeaf {
                    name,
                    key: hex::decode(key).unwrap(),
                    digest: crate::public::decode32(&digest).unwrap(),
                    axioms_ok,
                })
                .collect(),
        )
        .unwrap()
    };
    assert_eq!(
        tree.root(),
        request.public_env_root,
        "cache has another environment"
    );
    let job = Job {
        guest_export: &guest_export,
        tree: &tree,
        request: &request,
        table: t,
        model: m,
        budgets: &b,
        keys: &built.keys,
        jobs: 1,
        counter: None,
        on_counting_start: None,
        on_ready_leaf: None,
    };
    let children = |name: &str| crate::leaf::Children {
        exe: PathBuf::from(var("PICO_LEAN_BIN").expect("PICO_LEAN_BIN")),
        root: dir.join(name),
        heap_limit: guest_heap,
        limit: std::time::Duration::from_secs(3600),
        corrupt: None,
    };
    println!(
        "run\tleaf\tgiven\texport_bytes\twitness_bytes\testablished\tassumed\tcheck_bytes\t\
         check_requests\tcycles\tloading\theap\trows_low\trows_high\tprepare_s\tcheck_s\t\
         host_peak_mib\ttrue_cycles\tchunks\ttrue_rows\temulate_s"
    );
    // The most memory this process has held, which preparing a leaf's input sets.
    let host_peak_mib = || {
        let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
        let line = status.lines().find(|l| l.starts_with("VmHWM:"));
        line.and_then(|l| l.split_whitespace().nth(1)?.parse::<u64>().ok())
            .map_or(0, |kib| kib >> 10)
    };
    // What the profile run's check of each private declaration looked up, by name.
    let looked: HashMap<&str, BTreeSet<&str>> = profile
        .rows
        .iter()
        .zip(&profile.lookups)
        .map(|(row, found)| {
            let found = found.iter().map(|&i| a.names[i as usize].as_str());
            (a.names[row.index as usize].as_str(), found.collect())
        })
        .collect();
    let leaf_elf = std::fs::read(format!(
        "{}/../guest/elf/pico-lean-leaf.elf",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    let chosen: Vec<usize> = if run == "all" {
        (0..leaves.len()).collect()
    } else {
        let index = |which: &str| match which {
            "first" => 0,
            "middle" => leaves.len() / 2,
            "last" => leaves.len() - 1,
            n => n.parse().unwrap(),
        };
        run.split(',').map(index).collect()
    };
    for i in chosen {
        let units = leaves[i].units.clone();
        let wanted = wanted(&job, &units);
        let mut inputs = vec![("lookups", wanted.as_ref())];
        if wanted.is_none() {
            inputs.clear();
        }
        if wanted.is_none() || var("PICO_LEAN_PLAN_REACH").is_some() {
            inputs.push(("reach", None));
        }
        for (given, wanted) in inputs {
            let started = std::time::Instant::now();
            let input =
                LeafInput::build(&guest_export, &tree, &request, units.clone(), wanted).unwrap();
            let prepared = started.elapsed().as_secs_f64();
            let started = std::time::Instant::now();
            let run = children(&format!("run-{given}"))
                .run(&units, &input)
                .unwrap();
            let checked_in = started.elapsed().as_secs_f64();
            let Outcome::Accepted { checked, measured } = run else {
                println!("run\t{i}\t{given}\tREFUSED");
                continue;
            };
            // Declaration by declaration against the profile run.
            if given == "lookups" {
                let (leaf, accepted) = follow_leaf(&input);
                assert!(accepted && leaf.refused.is_none(), "leaf {i}");
                assert_eq!(leaf.passed.len(), checked.established.len(), "leaf {i}");
                for (name, found) in &leaf.passed {
                    let found: BTreeSet<&str> = found.iter().map(String::as_str).collect();
                    assert_eq!(looked[name.as_str()], found, "leaf {i}: {name}");
                }
            }
            let measured = measured.unwrap();
            let export_bytes = input.export.len() as u64;
            let (check_bytes, check_requests) = measured.checks();
            let cycles = m.cycles(export_bytes, check_bytes, check_requests);
            let band = m.rows.estimate(cycles, measured.heap_peak, b.chunk_log2);
            let emulated = var("PICO_LEAN_PLAN_EMULATE").map(|counters| {
                let started = std::time::Instant::now();
                let elements: Vec<Vec<u8>> = input.elements().iter().map(|e| e.to_vec()).collect();
                let run = rows::execute(
                    &leaf_elf,
                    &elements,
                    1 << b.chunk_log2,
                    counters.parse().unwrap(),
                    None,
                )
                .unwrap();
                format!(
                    "{}\t{}\t{}\t{:.0}",
                    run.cycles,
                    run.chunks,
                    run.rows.map_or_else(|e| e, |r| r.to_string()),
                    started.elapsed().as_secs_f64()
                )
            });
            println!(
                "run\t{i}\t{given}\t{export_bytes}\t{}\t{}\t{}\t{check_bytes}\t\
                 {check_requests}\t{cycles}\t{}\t{}\t{}\t{}\t{prepared:.1}\t{checked_in:.1}\t\
                 {}\t{}",
                input.witness.len(),
                checked.established.len(),
                checked.assumed.len(),
                m.loading(export_bytes),
                measured.heap_peak,
                band.low,
                band.high,
                host_peak_mib(),
                emulated.unwrap_or_default()
            );
        }
    }
}

// A stored split read back, and what admits a leaf for proving. No proof is made: every case
// of the second test ends in a refusal before the leaf program's keys are generated.

/// `split` under `dir` as `run` and the leaf checks leave it, with one byte vector per input
/// file of a leaf (the tests below never run a leaf).
fn store(case: &Case, split: &Checked, dir: &Path) {
    std::fs::create_dir_all(dir).unwrap();
    for leaf in &split.leaves {
        let of_leaf = crate::leaf::leaf_dir(dir, &leaf.units);
        std::fs::create_dir_all(&of_leaf).unwrap();
        let lists = AggRequest::from_leaves(0, &case.request, std::slice::from_ref(&leaf.checked));
        std::fs::write(of_leaf.join("record.bin"), leaf.checked.record.encode()).unwrap();
        std::fs::write(of_leaf.join("lists.bin"), lists.encode()).unwrap();
        for file in ["salt.bin", "request.bin", "export.bin", "witness.bin"] {
            std::fs::write(of_leaf.join(file), file).unwrap();
        }
    }
    std::fs::write(dir.join(AGG_REQUEST), split.request.encode()).unwrap();
    std::fs::write(dir.join(STATEMENT), split.statement.encode()).unwrap();
    std::fs::write(dir.join(PLAN), split.plan_json().to_string()).unwrap();
}

#[test]
fn a_stored_split_reads_back_and_a_changed_one_is_refused() {
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let cut = case.units() / 2;
    let split = case.split(&[cut], &InProcess).unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join("split");
    let refusal = || load(&dir, 23).unwrap_err().to_string();

    store(&case, &split, &dir);
    let read = load(&dir, 23).unwrap();
    assert_eq!(read.statement, split.statement);
    assert_eq!(read.leaves.len(), 2);
    for (a, b) in read.leaves.iter().zip(&split.leaves) {
        assert_eq!((&a.units, &a.checked), (&b.units, &b.checked));
    }

    // The statement stored beside the split is another one.
    let mut other = split.statement.clone();
    other.statement_digest[0] ^= 1;
    std::fs::write(dir.join(STATEMENT), other.encode()).unwrap();
    assert!(refusal().contains("for another statement"), "{}", refusal());

    // The plan has lost a leaf.
    store(&case, &split, &dir);
    let mut plan = split.plan_json();
    plan["leaves"].as_array_mut().unwrap().pop();
    std::fs::write(dir.join(PLAN), plan.to_string()).unwrap();
    assert!(
        refusal().contains("disagree on the number of leaves"),
        "{}",
        refusal()
    );

    // A record that is not the one its lists give: every byte of it but the ones the lists
    // carry themselves is held by the aggregator's walk.
    store(&case, &split, &dir);
    let record = crate::leaf::leaf_dir(&dir, &split.leaves[0].units).join("record.bin");
    let mut bytes = std::fs::read(&record).unwrap();
    bytes[40] ^= 1;
    std::fs::write(&record, bytes).unwrap();
    assert!(
        refusal().contains("does not hold together"),
        "{}",
        refusal()
    );

    // A split that is not there: the message says how to make one.
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(refusal().contains("no checked split here"), "{}", refusal());
}

#[test]
fn a_leaf_is_not_proved_without_its_own_count_within_the_limit() {
    use crate::{leaf, safety::Terminal, splitprove};
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let split = case.split(&[case.units() / 2], &InProcess).unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join("split");
    store(&case, &split, &dir);
    let of_leaf = leaf::leaf_dir(&dir, &split.leaves[0].units);
    let digest = {
        let mut hasher = Sha256::new();
        for element in leaf::read_input(&of_leaf).unwrap() {
            hasher.update((element.len() as u64).to_le_bytes());
            hasher.update(element);
        }
        hex::encode(hasher.finalize())
    };
    let count = |rows: u64, chunk_log2: u8, input: &str| {
        let line = format!("cycles=1 chunks=1 rows={rows} chunk_log2={chunk_log2} input={input}\n");
        std::fs::write(of_leaf.join(leaf::COUNT), line).unwrap();
    };
    let one = std::num::NonZeroUsize::MIN;
    let refusal = |uncounted: bool| {
        let settings = splitprove::Settings {
            chunk_log2: 23,
            concurrency: Some(one),
            emulation_workers: Some(one),
            uncounted,
            unchecked: Default::default(),
        };
        let term = Terminal::stderr().unwrap();
        let e = splitprove::prove_leaves(&split, &dir, &settings, Some(&[1]), false, &term)
            .unwrap_err();
        let text = format!("{e:#}");
        assert!(text.contains("leaf 1 of 2 is not proved"), "{text}");
        text
    };
    // Never run in the emulator.
    assert!(refusal(false).contains("has no count"));
    // Over the limit, at another chunk size, on another input: refused, and `--uncounted`,
    // which is for a leaf without a count, admits none of them.
    for uncounted in [false, true] {
        count(rows::LIMIT + 1, 23, &digest);
        assert!(refusal(uncounted).contains("cannot be proved"));
        count(1, 22, &digest);
        assert!(refusal(uncounted).contains("another chunk size"));
        count(1, 23, &"00".repeat(32));
        assert!(refusal(uncounted).contains("another input"));
    }
    // A leaf that does not exist.
    let settings = splitprove::Settings {
        chunk_log2: 23,
        concurrency: Some(one),
        emulation_workers: None,
        uncounted: false,
        unchecked: Default::default(),
    };
    let term = Terminal::stderr().unwrap();
    let e =
        splitprove::prove_leaves(&split, &dir, &settings, Some(&[3]), false, &term).unwrap_err();
    assert!(e.to_string().contains("there is no leaf 3"), "{e}");
}

#[test]
fn prepared_split_matches_standalone_table_and_lpt_dispatches_heaviest_first() {
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let profile = case.profile();
    let binary_len = stmt::encode_export(&case.guest_export).unwrap().len() as u64;

    let prepared =
        super::Prepared::build(&case.guest_export, &case.tree, &case.request.target).unwrap();
    let from_prepared = prepared
        .pre_table
        .finish(binary_len, &profile, true)
        .unwrap();
    let direct = crate::table::build(
        &case.guest_export,
        binary_len,
        stmt::pubenv::private_units(&case.guest_export, &case.tree).unwrap(),
        &profile,
        &case.request.target,
        true,
    )
    .unwrap();
    assert_eq!(from_prepared.table.units.len(), direct.table.units.len());
    assert_eq!(from_prepared.table.private, direct.table.private);
    assert_eq!(from_prepared.keys, direct.keys);

    // Construct two leaves where leaf 2 is much larger than leaf 1, and verify that with
    // `jobs = 2` the heavier leaf (starting at unit 1, spanning 1..units) starts properly while
    // `Checked::leaves` still come back in ascending unit order `[0..1, 1..N]`.
    let leaves = cutter::leaves_at(&case.built.table, &case.built.model, &case.budgets, &[1]);
    assert_eq!(leaves.len(), 2);
    assert!(leaves[1].estimate.cycles > leaves[0].estimate.cycles);
    let job = Job {
        jobs: 2,
        ..case.job()
    };
    let checked = check(&job, leaves, &InProcess).unwrap();
    assert_eq!(checked.leaves.len(), 2);
    assert_eq!(checked.leaves[0].units, 0..1);
    assert_eq!(checked.leaves[1].units, 1..case.units());
    assert_eq!(checked.statement.encode(), case.split_statement().unwrap());
}

#[test]
fn stage_a_refusal_skips_emulation_and_ready_hook_fires_only_for_settled_leaves() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    let mut case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let n = case.units();
    assert!(n >= 4);

    // 1. Native refusal in Stage A must never start Stage B (`on_counting_start` / `counter`).
    struct RefuseLast(usize);
    impl Runner for RefuseLast {
        fn run(&self, units: &Range<usize>, input: &LeafInput) -> anyhow::Result<Outcome> {
            if units.end == self.0 {
                Ok(Outcome::Refused {
                    at: None,
                    why: "bad last leaf".into(),
                })
            } else {
                InProcess.run(units, input)
            }
        }
    }
    let starts = AtomicUsize::new(0);
    let ready: Mutex<Vec<Range<usize>>> = Mutex::new(Vec::new());
    let counts = Counts(Mutex::new(Vec::new()));
    let on_start = |_: &[Range<usize>]| {
        starts.fetch_add(1, Ordering::Relaxed);
        Ok(())
    };
    let on_ready = |units: &Range<usize>, _: &Counted| {
        ready.lock().unwrap().push(units.clone());
        Ok(())
    };
    let leaves = cutter::leaves_at(&case.built.table, &case.built.model, &case.budgets, &[2]);
    let job = Job {
        jobs: 2,
        counter: Some(&counts),
        on_counting_start: Some(&on_start),
        on_ready_leaf: Some(&on_ready),
        ..case.job()
    };
    assert!(check(&job, leaves, &RefuseLast(n)).is_err());
    assert_eq!(starts.load(Ordering::Relaxed), 0);
    assert!(counts.0.lock().unwrap().is_empty());
    assert!(ready.lock().unwrap().is_empty());

    // 2. When a leaf exceeds `row_limit` (`1_000` rows per unit vs `row_limit = 2_000`), it is
    // cut in two without firing `on_ready_leaf`; only settled leaves (`<= 2_000`) fire
    // `on_ready_leaf`.
    case.budgets.row_limit = 2_000;
    let leaves = cutter::leaves_at(&case.built.table, &case.built.model, &case.budgets, &[]);
    let job = Job {
        jobs: 2,
        counter: Some(&counts),
        on_counting_start: Some(&on_start),
        on_ready_leaf: Some(&on_ready),
        ..case.job()
    };
    let checked = check(&job, leaves, &InProcess).unwrap();
    assert!(starts.load(Ordering::Relaxed) >= 2);
    let mut streamed = ready.into_inner().unwrap();
    streamed.sort_by_key(|r| (r.start, r.end));
    let expected_units: Vec<Range<usize>> =
        checked.leaves.iter().map(|l| l.units.clone()).collect();
    assert_eq!(streamed, expected_units);
}
