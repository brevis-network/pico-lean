//! The split check on real exports: every cut gives the statement of the unsplit check, the
//! cut moves where a check needs an earlier proof, and what is not an honest split is refused
//! by the leaf check or by the aggregator, never by the host.

use std::{ops::Range, path::PathBuf};

use super::*;
use crate::{
    cutter::Budgets,
    leaf::{InProcess, LeafInput, Outcome, Runner, QUIET},
    precheck,
    profile::Profile,
    stmt::{
        pubenv::{build_public_env_with, private_units, prune_for_guest},
        AxiomSpec, EnvLeaf, PublicWitness,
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

    /// The number of private units.
    fn units(&self) -> usize {
        self.built.table.private.len()
    }

    fn job(&self, move_cuts: bool) -> Job<'_> {
        Job {
            guest_export: &self.guest_export,
            tree: &self.tree,
            request: &self.request,
            table: &self.built.table,
            model: &self.built.model,
            budgets: &self.budgets,
            position_of: &self.built.position_of,
            jobs: 4,
            move_cuts,
        }
    }

    /// The statement of the unsplit check, encoded; a refusal as its message.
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
    fn split(
        &self,
        cuts: &[usize],
        runner: &dyn Runner,
        move_cuts: bool,
    ) -> Result<Checked, Failure> {
        let leaves = cutter::leaves_at(&self.built.table, &self.built.model, &self.budgets, cuts);
        check(&self.job(move_cuts), leaves, runner)
    }
}

fn tracked(dir: &str, file: &str) -> Vec<u8> {
    let path = PathBuf::from(format!(
        "{}/../guest/statement/tests/{dir}/{file}.ndjson",
        env!("CARGO_MANIFEST_DIR")
    ));
    std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// An export `tests/scripts/gen_exports.sh` wrote, when `PICO_LEAN_EXPORTS` names their directory.
fn generated(file: &str) -> Option<Vec<u8>> {
    let dir = PathBuf::from(std::env::var_os("PICO_LEAN_EXPORTS")?);
    Some(std::fs::read(dir.join(file)).unwrap_or_else(|e| panic!("{file}: {e}")))
}

/// Every way of cutting `case` into two leaves, then finer cuts: one unit a leaf, and a new
/// leaf at every second and at every third unit. Each must be accepted with the statement of
/// the unsplit check. Returns the number of splits tried.
fn every_cut_agrees(name: &str, case: &Case) -> usize {
    let want = case
        .unsplit()
        .unwrap_or_else(|e| panic!("{name}: unsplit: {e}"));
    let n = case.units();
    let mut cuts: Vec<Vec<usize>> = vec![vec![]];
    cuts.extend((1..n).map(|c| vec![c]));
    cuts.push((1..n).collect());
    cuts.push((1..n).filter(|c| c % 2 == 1).collect());
    cuts.push((1..n).filter(|c| c % 3 == 0).collect());
    cuts.sort();
    cuts.dedup();
    for c in &cuts {
        let split = case
            .split(c, &InProcess, false)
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
    }
    cuts.len()
}

#[test]
fn every_cut_of_the_tracked_fixtures_gives_the_unsplit_statement() {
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
    eprintln!("{tried} splits of the tracked fixtures agree with the unsplit check");
}

/// The examples and the test projects, from their generated exports: the proof's export with
/// everything outside the project's namespace public.
#[test]
fn every_cut_of_the_examples_and_test_projects_gives_the_unsplit_statement() {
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
        let Some(export) = generated(file) else {
            eprintln!("skipped: set PICO_LEAN_EXPORTS to the generated exports");
            return;
        };
        let case = Case::new(&export, &[namespace], target);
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
    let want = case.unsplit().unwrap();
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
    let split = check(&case.job(false), leaves, &InProcess).unwrap();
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
fn a_check_that_needs_an_earlier_proof_moves_the_cut() {
    // `depth_zero` checks only while the proof of `reach_zero` can be unfolded.
    let case = Case::new(&tracked("split", "Unfold"), &["Priv"], "Priv.target");
    let want = case.unsplit().unwrap();
    let position = |name: &str| case.built.position_of[name];
    let (theorem, user) = (position("Priv.reach_zero"), position("Priv.depth_zero"));
    assert!(theorem < user);
    // A cut between the two: the leaf with `depth_zero` has `reach_zero` as an axiom.
    let cut = [user];
    let refused = case.split(&cut, &InProcess, false).unwrap_err();
    assert!(
        refused.public.contains("leaf 2 of 2 did not pass"),
        "{}",
        refused.public
    );
    // The name is in the private part only.
    assert!(!refused.public.contains("depth_zero"));
    assert!(refused.private.unwrap().contains("Priv.depth_zero"));
    // With the unsplit check passed, the cut moves to after `depth_zero`.
    let moved = case.split(&cut, &InProcess, true).unwrap();
    assert_eq!(moved.statement.encode(), want);
    assert_eq!(moved.notes.len(), 1, "{:?}", moved.notes);
    assert!(moved.notes[0].starts_with("a cut was moved"));
    let ranges: Vec<Range<usize>> = moved.leaves.iter().map(|l| l.units.clone()).collect();
    if user + 1 < case.units() {
        assert_eq!(ranges, [0..user + 1, user + 1..case.units()]);
    } else {
        let whole = 0..case.units();
        assert_eq!(ranges, [whole]);
    }
    // One unit a leaf: the cut moves back until `reach_zero` and `depth_zero` share a leaf.
    let all: Vec<usize> = (1..case.units()).collect();
    let moved = case.split(&all, &InProcess, true).unwrap();
    assert_eq!(moved.statement.encode(), want);
    let holds = |p: usize| {
        moved
            .leaves
            .iter()
            .position(|l| l.units.contains(&p))
            .unwrap()
    };
    assert_eq!(holds(theorem), holds(user));
    assert_eq!(moved.notes.len(), user - theorem);
    // Where the two are in one leaf from the start, nothing moves.
    let kept = case.split(&[theorem], &InProcess, true).unwrap();
    assert!(kept.notes.is_empty());
    assert_eq!(kept.leaves.len(), 2);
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
    let refused = case.split(&[cut], &bad_path, false).unwrap_err();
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
    let refused = case.split(&[cut], &trailing, false).unwrap_err();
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
    let refused = case.split(&[cut], &dropped, false).unwrap_err();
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
    let refused = case.split(&[cut], &passed_off, false).unwrap_err();
    assert_eq!(refused.public, "the aggregator refuses the leaves");
    // No leaf established it, so the aggregator's map does not hold it.
    let why = refused.private.unwrap();
    assert!(why.contains("assum"), "{why}");
}

#[test]
fn the_aggregator_and_the_claims_refuse_lists_and_orders_no_leaf_run_gave() {
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let cut = case.units() / 2;
    let split = case.split(&[cut], &InProcess, false).unwrap();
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
fn a_leaf_over_the_heap_is_cut_again_and_a_declaration_over_it_alone_is_refused() {
    let case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let want = case.unsplit().unwrap();
    let split = case.split(&[], &HeapFor(3), false).unwrap();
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

    let refused = case.split(&[], &HeapFor(0), false).unwrap_err();
    assert!(refused
        .public
        .contains("one private declaration alone needs more"));
    let name = refused.private.unwrap();
    assert!(name.contains("Priv."), "{name}");
    assert!(!refused.public.contains("Priv."));
}

/// Reports every leaf as measured at a million requested bytes per unit.
struct Measures;

impl Runner for Measures {
    fn run(&self, units: &Range<usize>, input: &LeafInput) -> anyhow::Result<Outcome> {
        Ok(match InProcess.run(units, input)? {
            Outcome::Accepted { checked, .. } => Outcome::Accepted {
                checked,
                measured: Some(precheck::Estimate {
                    heap_peak: 0,
                    bytes: units.len() as u64 * 1_000_000,
                    load_bytes: 250_000,
                }),
            },
            other => other,
        })
    }
}

#[test]
fn a_leaf_measured_over_the_row_limit_is_cut_again() {
    let mut case = Case::new(&tracked("split", "Chain"), &["Priv"], "Priv.target");
    let want = case.unsplit().unwrap();
    // A limit that a leaf of one unit meets as measured (a million requested bytes and an
    // export of a few kilobytes) and a leaf of two (two million) does not.
    let model = case.built.model;
    case.budgets.row_limit = model.rows.estimate(model.cycles(1_500_000, 0), 0, 23).high;
    let split = case.split(&[], &Measures, false).unwrap();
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
        .all(|c| c.cycles == model.cycles(1_000_000, c.export_bytes)));
    assert!(costs
        .iter()
        .all(|c| c.loading == model.cycles(250_000, c.export_bytes)));
    // Below what one unit takes, no cut helps.
    case.budgets.row_limit = 1;
    let refused = case.split(&[], &Measures, false).unwrap_err();
    assert!(
        refused.public.contains("no cut helps"),
        "{}",
        refused.public
    );
}

/// The plan the cutter gives for an input profiled elsewhere, without running a leaf: for
/// looking at inputs too large to check in a test.
///
/// `PICO_LEAN_PLAN_DIR` holds the unsplit guest input as `prove` leaves it in `private/`
/// (`guest-export.ndjson`, `guest-export.bin`, `witness.bin`) and `profile.txt`, which
/// `pico-lean __profile guest-export.bin request.bin witness.bin profile.txt` writes.
/// `PICO_LEAN_PLAN_CYCLES` is the cycle budget of a leaf (default: the tool's). With
/// `PICO_LEAN_PLAN_CUTS`, a file of lines `<first> <end>` in declaration indices of the export,
/// the leaves are those and not the cutter's.
#[test]
#[ignore = "needs PICO_LEAN_PLAN_DIR"]
fn plan_of_a_profiled_input() {
    use crate::prove::millions;
    let dir = PathBuf::from(std::env::var_os("PICO_LEAN_PLAN_DIR").expect("PICO_LEAN_PLAN_DIR"));
    let read = |name: &str| std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
    let guest_export = read("guest-export.ndjson");
    let binary_len = std::fs::metadata(dir.join("guest-export.bin"))
        .unwrap()
        .len();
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
    let built = table::build(&guest_export, binary_len, private, &profile).unwrap();
    let (t, m) = (&built.table, &built.model);

    let elf = format!(
        "{}/../guest/elf/pico-lean-guest.elf",
        env!("CARGO_MANIFEST_DIR")
    );
    let guest_heap = crate::heapsim::guest_heap_bytes(&std::fs::read(elf).unwrap()).unwrap();
    let cycles = std::env::var("PICO_LEAN_PLAN_CYCLES")
        .map_or(cutter::DEFAULT_LEAF_CYCLES, |c| c.parse().unwrap());
    let b = Budgets {
        cycles,
        heap: guest_heap / 100 * cutter::DEFAULT_LEAF_HEAP_PERCENT,
        heap_alone: guest_heap,
        row_limit: rows::LIMIT,
        chunk_log2: 23,
    };
    println!(
        "{} private declarations in {} units, {} public; export {} bytes; loading scale {:.3}",
        built.position_of.len(),
        t.private.len(),
        a.keys.len() - built.position_of.len(),
        binary_len,
        m.load_scale
    );
    println!(
        "in one run: guest heap {} MiB; about {} cycles, {} of it loading",
        profile.heap_peak >> 20,
        millions(m.cycles(profile.bytes, binary_len)),
        millions(m.cycles(profile.ready.bytes, binary_len))
    );
    let leaves = match std::env::var_os("PICO_LEAN_PLAN_CUTS") {
        None => cutter::cut(t, m, &b).unwrap_or_else(|r| {
            panic!(
                "{}; the declaration: {:?}",
                r.public_message(),
                r.private_name()
            )
        }),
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
    for line in cutter::describe("split plan", &estimates, &agg, &b) {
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
}
