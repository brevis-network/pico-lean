//! A proof checked in several parts, natively: every leaf's check, then the aggregator's walk
//! over the leaves' lists.
//!
//! This is the precheck of a split proof. The leaves are the cutter's; each is built from the
//! unsplit guest export and run through the leaf check, the code the leaf guest runs. A leaf
//! that does not fit, or that fails only because of where the cut is, is cut again. Then the
//! aggregator's function, the code the aggregator guest runs, walks the leaves' lists.
//!
//! Where the proofs are made later: each leaf's input goes to the leaf guest (`LeafInput::
//! elements`), its committed bytes must be the record its native run returned, and the
//! aggregator guest is given `Checked::request`.

use std::{
    collections::{BTreeSet, HashMap, HashSet},
    ops::Range,
    path::{Path, PathBuf},
    sync::Mutex,
    time::Duration,
};

use sha2::{Digest, Sha256};

use crate::{
    cutter::{self, Budgets, CostModel, Leaf, LeafEstimate, Table},
    leaf::{LeafInput, Outcome, Runner},
    rows,
    stmt::{
        self, AggRequest, GuestRequest, LeafChecked, LeafProgram, PublicEnvTree, PublicStatement,
    },
};

/// What a split check works on.
pub struct Job<'a> {
    /// The unsplit guest export, as NDJSON.
    pub guest_export: &'a [u8],
    pub tree: &'a PublicEnvTree,
    pub request: &'a GuestRequest,
    pub table: &'a Table,
    pub model: &'a CostModel,
    pub budgets: &'a Budgets,
    /// The position, in checked order, of the private unit that holds each private name.
    pub position_of: &'a HashMap<String, usize>,
    /// The name keys of every unit's declarations, by the unit's index in the table.
    pub keys: &'a [Vec<Vec<u8>>],
    /// Leaf checks to run at once.
    pub jobs: usize,
    /// Whether a leaf whose check is refused is joined to the leaf before it and tried again.
    /// Right when the unsplit check has accepted the same proof: the refusal then comes from
    /// where the cut is. Off, a refusal ends the run.
    pub move_cuts: bool,
}

/// What the leaf precheck measured of one leaf, with the cycles and rows that follow from it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Measured {
    pub export_bytes: u64,
    pub cycles: u64,
    /// The cycles before the first check.
    pub loading: u64,
    pub heap: u64,
    pub rows: rows::Estimate,
}

/// One leaf whose check passed.
#[derive(Clone, Debug)]
pub struct LeafDone {
    pub units: Range<usize>,
    pub estimate: LeafEstimate,
    pub measured: Option<Measured>,
    pub checked: LeafChecked,
    /// Whether the leaf was given everything its units reach, because its check did not pass
    /// with only what the profile saw its checks look up.
    pub whole_reach: bool,
}

/// A split whose leaves and aggregator all accept.
#[derive(Debug)]
pub struct Checked {
    pub leaves: Vec<LeafDone>,
    /// The aggregator's input.
    pub request: AggRequest,
    /// What the aggregator commits.
    pub statement: PublicStatement,
    /// What happened to the cut on the way, for the terminal: no private name in it.
    pub notes: Vec<String>,
    /// Whether the leaves were given only what their checks look up.
    pub by_lookups: bool,
}

/// Why a split check stopped. `private` can name declarations and goes to the private log.
#[derive(Debug)]
pub struct Failure {
    pub public: String,
    pub private: Option<String>,
}

impl Failure {
    fn new(public: impl Into<String>) -> Self {
        Failure {
            public: public.into(),
            private: None,
        }
    }

    fn with(public: impl Into<String>, private: impl Into<String>) -> Self {
        Failure {
            public: public.into(),
            private: Some(private.into()),
        }
    }
}

impl From<anyhow::Error> for Failure {
    fn from(e: anyhow::Error) -> Self {
        // An error of the pruner or of a decoder can name a declaration.
        Failure::with(
            "a leaf of the split could not be built or run",
            format!("{e:#}"),
        )
    }
}

/// The table of leaf programs the native aggregator walk is given.
///
/// In the aggregator guest this is a constant of its source: the leaf ELF's program id beside
/// the leaf's checker identity. No leaf ELF exists on this path, and natively nothing compares
/// the id with a program, so it is zeros here; the checker identity is the real one, which makes
/// the native statement the one the aggregator guest will commit.
pub fn native_programs() -> [LeafProgram; 1] {
    [LeafProgram {
        leaf_id: [0; 8],
        checker_id: stmt::checker_id(),
    }]
}

/// Run the aggregator's function on `request` and hold its claims to the records the leaf runs
/// returned, in order: natively this stands for Pico checking each claim against a proof of
/// the leaf program. Returns the statement the aggregator commits.
pub fn aggregate(request: &AggRequest, leaves: &[LeafChecked]) -> Result<PublicStatement, Failure> {
    let aggregated = stmt::aggregate(&native_programs(), request)
        .map_err(|e| Failure::with("the aggregator refuses the leaves", e.to_string()))?;
    let claimed = aggregated.claims.iter().map(|c| c.record_digest);
    let committed = leaves
        .iter()
        .map(|l| <[u8; 32]>::from(Sha256::digest(l.record.encode())));
    if !claimed.eq(committed) {
        return Err(Failure::new(
            "the aggregator claims a leaf record that no leaf run returned",
        ));
    }
    Ok(aggregated.statement)
}

/// One leaf while the split is being checked.
struct Slot {
    units: Range<usize>,
    estimate: LeafEstimate,
    done: Option<(LeafChecked, Option<Measured>)>,
    whole_reach: bool,
}

/// What one run of a leaf came to, with the failed declaration already placed.
struct Ran {
    outcome: Outcome,
    export_bytes: u64,
    /// The declaration whose check did not return: its name, and its unit's position.
    at: Option<(String, Option<usize>)>,
    /// The leaf was run a second time, with everything its units reach.
    whole_reach: bool,
}

/// The name keys of the declarations the leaf of `units` is given beside its own: those of the
/// units its checks looked up in the profile run and, in the leaf that establishes the target,
/// of the units the target's statement reaches. `None` when leaves are given everything their
/// units reach.
pub fn wanted(job: &Job<'_>, units: &Range<usize>) -> Option<HashSet<Vec<u8>>> {
    let t = job.table;
    if !t.by_lookups {
        return None;
    }
    let mut wanted = HashSet::new();
    for &unit in &t.private[units.clone()] {
        let statement = t.target.as_ref().filter(|(target, _)| *target == unit);
        let statement = statement.map_or(&[][..], |(_, reached)| reached);
        for &given in t.units[unit as usize].lookups.iter().chain(statement) {
            wanted.extend(job.keys[given as usize].iter().cloned());
        }
    }
    Some(wanted)
}

fn run_one(job: &Job<'_>, runner: &dyn Runner, units: &Range<usize>) -> Result<Ran, Failure> {
    let build = |wanted: Option<&HashSet<Vec<u8>>>| {
        LeafInput::build(
            job.guest_export,
            job.tree,
            job.request,
            units.clone(),
            wanted,
        )
    };
    let wanted = wanted(job, units);
    let mut input = build(wanted.as_ref())?;
    let mut outcome = runner.run(units, &input)?;
    // The leaf's check on its reduced input is the gate: the guest will run the same check on
    // the same bytes. If it is refused, the leaf is tried with everything its units reach,
    // which the reduction may have cut into (the check can differ from the profile's where an
    // earlier private theorem is an axiom here).
    let mut whole_reach = false;
    if wanted.is_some() && matches!(outcome, Outcome::Refused { .. }) {
        let whole = build(None)?;
        let again = runner.run(units, &whole)?;
        if matches!(again, Outcome::Accepted { .. }) {
            (input, outcome, whole_reach) = (whole, again, true);
        }
    }
    let at = match &outcome {
        Outcome::OutOfHeap { at } | Outcome::Refused { at, .. } => *at,
        _ => None,
    };
    let at = at.and_then(|index| input.name_at(index)).map(|name| {
        let position = job.position_of.get(&name).copied();
        (name, position)
    });
    Ok(Ran {
        outcome,
        export_bytes: input.export.len() as u64,
        at,
        whole_reach,
    })
}

/// Run the leaves at `pending`, `job.jobs` at a time; results in the order of `pending`.
fn run_pending(
    job: &Job<'_>,
    runner: &dyn Runner,
    slots: &[Slot],
    pending: &[usize],
) -> Vec<Result<Ran, Failure>> {
    let next = Mutex::new(0);
    let results: Vec<Mutex<Option<Result<Ran, Failure>>>> =
        pending.iter().map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..job.jobs.clamp(1, pending.len().max(1)) {
            scope.spawn(|| loop {
                let k = {
                    let mut next = next.lock().unwrap();
                    *next += 1;
                    *next - 1
                };
                let Some(&slot) = pending.get(k) else { break };
                let ran = run_one(job, runner, &slots[slot].units);
                *results[k].lock().unwrap() = Some(ran);
            });
        }
    });
    results
        .into_iter()
        .map(|r| r.into_inner().unwrap().expect("every pending leaf was run"))
        .collect()
}

/// The name of the first declaration of the private unit at `position`. Private.
fn unit_name<'a>(job: &Job<'a>, position: usize) -> &'a str {
    &job.table.units[job.table.private[position] as usize].name
}

/// Rounds of leaf checks before the run gives up: every round either finishes or changes the
/// cut, and a cut can be moved at most once per position, so this is never reached by an honest
/// run.
fn max_rounds(units: usize) -> usize {
    2 * units + 4
}

/// Check the split `cut` of the job's proof: every leaf through `runner`, then the aggregator.
///
/// - A leaf over the leaf guest's heap, or measured over the row limit, is cut in two near the
///   middle of its check work and both halves are run.
/// - With `job.move_cuts`, a leaf whose check is refused is joined to the leaf before it: a
///   check can need the proof of an earlier private theorem, which only the leaf that
///   establishes the theorem has. The cut is moved to just after the declaration that failed,
///   and positions between the old cut and that declaration are not cut again.
pub fn check(job: &Job<'_>, cut: Vec<Leaf>, runner: &dyn Runner) -> Result<Checked, Failure> {
    let mut slots: Vec<Slot> = cut
        .into_iter()
        .map(|l| Slot {
            units: l.units,
            estimate: l.estimate,
            done: None,
            whole_reach: false,
        })
        .collect();
    // Positions where no new leaf may start.
    let mut glued: BTreeSet<usize> = BTreeSet::new();
    let mut notes = Vec::new();
    let slot = |units: Range<usize>| Slot {
        estimate: cutter::estimate(job.table, job.model, job.budgets, units.clone()),
        units,
        done: None,
        whole_reach: false,
    };
    for _ in 0..max_rounds(job.table.private.len()) {
        let pending: Vec<usize> = (0..slots.len())
            .filter(|&i| slots[i].done.is_none())
            .collect();
        if pending.is_empty() {
            break;
        }
        let mut ran: Vec<Option<Result<Ran, Failure>>> = run_pending(job, runner, &slots, &pending)
            .into_iter()
            .map(Some)
            .collect();
        // From the last leaf to the first, so that a change to the cut moves no leaf that is
        // still to be looked at.
        for k in (0..pending.len()).rev() {
            let i = pending[k];
            // `None`: the leaf before a refused one, which was joined to it.
            let Some(result) = ran[k].take() else {
                continue;
            };
            let Ran {
                outcome,
                export_bytes,
                at,
                whole_reach,
            } = result?;
            if whole_reach {
                notes.push(format!(
                    "leaf {} was given every declaration its own reach: with only those its \
                     checks looked up in the profile run, its check did not pass",
                    i + 1
                ));
                slots[i].whole_reach = true;
            }
            let units = slots[i].units.clone();
            let halves = |glued: &BTreeSet<usize>| {
                cutter::halve(job.table, &units, |p| !glued.contains(&p))
                    .map(|p| [slot(units.start..p), slot(p..units.end)])
            };
            let failed_at = || match &at {
                Some((name, _)) => format!("the declaration being checked: {name}"),
                None => "no declaration was being checked".to_string(),
            };
            match outcome {
                Outcome::Accepted { checked, measured } => {
                    let measured = measured.map(|m| {
                        let cycles = job.model.cycles(m.bytes, export_bytes);
                        Measured {
                            export_bytes,
                            cycles,
                            loading: job.model.cycles(m.load_bytes, export_bytes),
                            heap: m.heap_peak,
                            rows: job.model.rows.estimate(
                                cycles,
                                m.heap_peak,
                                job.budgets.chunk_log2,
                            ),
                        }
                    });
                    let limit = job.budgets.row_limit;
                    match measured {
                        Some(m) if units.len() == 1 && m.rows.low > limit => {
                            return Err(Failure::with(
                                format!(
                                    "one private declaration alone takes about {} cycles to \
                                     check, and at least {} units of global rows where one \
                                     proof has {limit}: no cut helps",
                                    crate::prove::millions(m.cycles),
                                    m.rows.low
                                ),
                                format!("the declaration: {}", unit_name(job, units.start)),
                            ));
                        }
                        Some(m) if units.len() > 1 && m.rows.high > limit => {
                            match halves(&glued) {
                                Some(two) => {
                                    notes.push(
                                    "a leaf measured over the limit of global rows was cut in two"
                                        .to_string(),
                                );
                                    slots.splice(i..=i, two);
                                }
                                None => return Err(Failure::new(
                                    "a leaf is measured over the limit of global rows, and its \
                                     declarations have to stay in one leaf: each check needs \
                                     the proof of an earlier private theorem of the same leaf",
                                )),
                            }
                        }
                        _ => slots[i].done = Some((*checked, measured)),
                    }
                }
                Outcome::OutOfHeap { .. } => match halves(&glued) {
                    Some(two) => {
                        notes.push(
                            "a leaf ran out of guest heap in its native check and was cut in two"
                                .to_string(),
                        );
                        slots.splice(i..=i, two);
                    }
                    None if units.len() == 1 => {
                        return Err(Failure::with(
                            format!(
                                "one private declaration alone needs more than the {} MiB of \
                                 guest heap a leaf has: no cut helps",
                                job.budgets.heap_alone >> 20
                            ),
                            format!("the declaration: {}", unit_name(job, units.start)),
                        ));
                    }
                    None => {
                        return Err(Failure::with(
                            "a leaf runs out of guest heap, and its declarations have to stay \
                             in one leaf: each check needs the proof of an earlier private \
                             theorem of the same leaf",
                            failed_at(),
                        ))
                    }
                },
                Outcome::Refused { why, .. } if !job.move_cuts || i == 0 => {
                    return Err(Failure::with(
                        format!(
                            "the check of leaf {} of {} did not pass",
                            i + 1,
                            slots.len()
                        ),
                        format!("{why}; {}", failed_at()),
                    ));
                }
                Outcome::Refused { why, .. } => {
                    // The unsplit check accepts this proof, so the leaf fails because of the
                    // cut before it. Join it to the leaf before, up to the declaration that
                    // failed when that is known.
                    let before = slots[i - 1].units.clone();
                    let failed = at
                        .as_ref()
                        .and_then(|(_, position)| *position)
                        .filter(|p| units.contains(p));
                    let end = failed.map_or(units.end, |p| p + 1);
                    glued.extend(units.start..end);
                    let mut joined = vec![slot(before.start..end)];
                    if end < units.end {
                        joined.push(slot(end..units.end));
                    }
                    if !cutter::within(&joined[0].estimate, job.budgets) {
                        return Err(Failure::with(
                            "the check of a declaration needs the proof of an earlier private \
                             theorem in its own leaf, and one leaf that holds both is over the \
                             budgets. Raise --split-cycles or --split-heap-mib",
                            format!("{why}; {}", failed_at()),
                        ));
                    }
                    notes.push(format!(
                        "a cut was moved: the check of a declaration of leaf {} passes only in \
                         the leaf that establishes an earlier private theorem it uses, whose \
                         proof the checker unfolds",
                        i + 1
                    ));
                    slots.splice(i - 1..=i, joined);
                    // The leaf before is run again as part of the joined one.
                    if k > 0 && pending[k - 1] == i - 1 {
                        ran[k - 1] = None;
                    }
                }
                Outcome::Crashed { why } => {
                    return Err(Failure::with(
                        format!(
                            "the native check of leaf {} of {} ended abnormally: {why}. If its \
                             log shows a stack overflow, a declaration is too deep for the \
                             guest's stack and no cut helps",
                            i + 1,
                            slots.len()
                        ),
                        failed_at(),
                    ));
                }
            }
        }
    }
    if slots.iter().any(|s| s.done.is_none()) {
        return Err(Failure::new(
            "the split did not settle: the cut kept changing",
        ));
    }
    let leaves: Vec<LeafDone> = slots
        .into_iter()
        .map(|s| {
            let (checked, measured) = s.done.expect("every leaf is done");
            LeafDone {
                units: s.units,
                estimate: s.estimate,
                measured,
                checked,
                whole_reach: s.whole_reach,
            }
        })
        .collect();
    let checked: Vec<LeafChecked> = leaves.iter().map(|l| l.checked.clone()).collect();
    let request = AggRequest::from_leaves(0, job.request, &checked);
    let statement = aggregate(&request, &checked)?;
    Ok(Checked {
        leaves,
        request,
        statement,
        notes,
        by_lookups: job.table.by_lookups,
    })
}

impl Checked {
    /// The estimated run of the aggregator on this split, from the lists it will walk.
    pub fn aggregator(&self) -> cutter::AggEstimate {
        let work = self.request.work();
        cutter::aggregator_estimate(work.leaves.len() as u64, work.entries())
    }

    /// What the leaf prechecks measured, where they measured, else the estimates.
    pub fn costs(&self) -> Vec<LeafEstimate> {
        self.leaves
            .iter()
            .map(|l| match l.measured {
                Some(m) => LeafEstimate {
                    export_bytes: m.export_bytes,
                    cycles: m.cycles,
                    loading: m.loading,
                    heap: m.heap,
                    rows: m.rows,
                    ..l.estimate
                },
                None => l.estimate,
            })
            .collect()
    }

    /// The plan as it ended, for `private/split/plan.json`: the cut and the costs. Private: it
    /// holds the number of private declarations and where the cuts are.
    pub fn plan_json(&self) -> serde_json::Value {
        let leaves: Vec<serde_json::Value> = self
            .leaves
            .iter()
            .map(|l| {
                serde_json::json!({
                    "units": [l.units.start, l.units.end],
                    "established": l.checked.established.len(),
                    "assumed": l.checked.assumed.len(),
                    "reports_target": l.checked.record.target.is_some(),
                    "given_its_whole_reach": l.whole_reach || !self.by_lookups,
                    "public": l.estimate.public,
                    "estimated": {
                        "export_bytes": l.estimate.export_bytes,
                        "cycles": l.estimate.cycles,
                        "loading_cycles": l.estimate.loading,
                        "heap": l.estimate.heap,
                        "stack": l.estimate.stack,
                    },
                    "measured": l.measured.map(|m| serde_json::json!({
                        "export_bytes": m.export_bytes,
                        "cycles": m.cycles,
                        "loading_cycles": m.loading,
                        "heap": m.heap,
                    })),
                    "record_sha256": hex::encode(Sha256::digest(l.checked.record.encode())),
                })
            })
            .collect();
        let work = self.request.work();
        serde_json::json!({
            "leaves": leaves,
            "aggregator": {
                "entries": work.entries(),
                "bytes_hashed": work.bytes_hashed(),
                "request_bytes": work.request_bytes,
                "estimated_cycles": self.aggregator().cycles,
            },
            "notes": self.notes,
        })
    }
}

/// What the command line gives a split check.
pub struct RunArgs<'a> {
    /// `private/split/`: everything the split writes. Private.
    pub dir: &'a Path,
    /// The unsplit guest input as files: the binary export, the request, the witness.
    pub export_bin: &'a Path,
    pub request_bin: &'a Path,
    pub witness_bin: &'a Path,
    /// The unsplit guest export as NDJSON, and the size of its binary form.
    pub guest_export: &'a [u8],
    pub binary_len: u64,
    pub tree: &'a PublicEnvTree,
    pub request: &'a GuestRequest,
    /// The statement the verifier expects.
    pub expected: &'a PublicStatement,
    /// The heap of the guest a leaf runs in, in bytes, and whether the leaf prechecks hold the
    /// leaves to it.
    pub guest_heap: u64,
    pub enforce_heap: bool,
    /// `--split-cycles` and `--split-heap-mib`.
    pub cycles: Option<u64>,
    pub heap_mib: Option<u64>,
    pub chunk_log2: u8,
    /// How long the profile run and each leaf check may take.
    pub limit: Duration,
    /// Leaf checks to run at once.
    pub jobs: usize,
    /// Whether a leaf is given only the declarations its checks look up (the default), or
    /// everything its units reach.
    pub by_lookups: bool,
    /// Testing: start a new leaf at each of these positions, whatever the budgets say.
    pub cuts: Option<Vec<usize>>,
    /// Testing: flip a byte of the witness of the leaf that starts at this position.
    pub corrupt_leaf: Option<usize>,
}

/// A native stack depth worth a warning: the guest's stack is 8 MiB, and its frames are not the
/// host's.
const DEEP_STACK: u64 = 4 << 20;

/// The split precheck of `pico-lean prove`: profile the unsplit check, cut, check every leaf
/// and the aggregator natively, and require the expected statement. The plan and the progress go
/// to stderr without a private name; what names declarations goes to files under `a.dir`.
pub fn run(a: &RunArgs<'_>) -> anyhow::Result<Checked> {
    use anyhow::{bail, ensure, Context};

    use crate::prove::millions;
    // Nothing of an earlier split is reused: its leaves were cut for another proof or budget.
    match std::fs::remove_dir_all(a.dir) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
            return Err(e).with_context(|| format!("cannot clear `{}`", a.dir.display()))
        }
        _ => {}
    }
    std::fs::create_dir_all(a.dir)
        .with_context(|| format!("cannot create `{}`", a.dir.display()))?;
    let private_log = |name: &str, text: &str| -> PathBuf {
        let path = a.dir.join(name);
        // Best effort: the error that follows names the path either way.
        let _ = std::fs::write(&path, format!("{text}\n"));
        path
    };

    eprintln!("native check with a profile of every private declaration (nanoda, same checker as the guest)");
    let profile = crate::profile::run(
        a.export_bin,
        a.request_bin,
        a.witness_bin,
        &a.dir.join("profile.txt"),
        &a.dir.join("profile.log"),
        a.limit,
    )?;
    ensure!(
        profile.statement == a.expected.encode(),
        "the native check accepted the proof, but for a different statement than the \
         challenge's: the theorem's statement, the axiom whitelist or the public environment \
         does not match"
    );
    let built = stmt::pubenv::private_units(a.guest_export, a.tree)
        .map_err(anyhow::Error::from)
        .and_then(|private| {
            crate::table::build(
                a.guest_export,
                a.binary_len,
                private,
                &profile,
                &a.request.target,
                a.by_lookups,
            )
        })
        .map_err(|e| {
            let log = private_log("table.log", &format!("{e:#}"));
            anyhow::anyhow!(
                "the costs of the private declarations could not be tabulated; details in {} \
                 (private)",
                log.display()
            )
        })?;
    let unsplit_cycles = built.model.cycles(profile.bytes, a.binary_len);
    eprintln!(
        "estimate, in one run: guest heap {} of {} MiB; about {} cycles, {} of it loading",
        profile.heap_peak.div_ceil(1 << 20),
        a.guest_heap >> 20,
        millions(unsplit_cycles),
        millions(built.model.cycles(profile.ready.bytes, a.binary_len))
    );
    let deepest = built.table.units.iter().map(|u| u.stack).max().unwrap_or(0);
    if deepest > DEEP_STACK {
        eprintln!(
            "WARNING: the deepest check uses about {} MiB of stack natively, and the guest has \
             8 MiB: if a leaf's guest run overflows its stack, no cut helps",
            deepest.div_ceil(1 << 20)
        );
    }

    let budgets = Budgets {
        cycles: a.cycles.unwrap_or(cutter::DEFAULT_LEAF_CYCLES),
        heap: a.heap_mib.map_or(
            a.guest_heap / 100 * cutter::DEFAULT_LEAF_HEAP_PERCENT,
            |mib| mib << 20,
        ),
        heap_alone: a.guest_heap,
        row_limit: rows::LIMIT,
        chunk_log2: a.chunk_log2,
    };
    let leaves = match &a.cuts {
        Some(cuts) => {
            let n = built.table.private.len();
            ensure!(
                cuts.windows(2).all(|w| w[0] < w[1]) && cuts.iter().all(|&c| c > 0 && c < n),
                "split-at: positions must ascend and lie strictly inside the {n} private units"
            );
            cutter::leaves_at(&built.table, &built.model, &budgets, cuts)
        }
        None => match cutter::cut(&built.table, &built.model, &budgets) {
            Ok(leaves) => leaves,
            Err(refusal) => {
                let name = refusal.private_name().unwrap_or("none");
                let log = private_log("refusal.log", &format!("the declaration: {name}"));
                bail!(
                    "this proof cannot be split: {}. Its name is in {} (private). Nothing was \
                     proved",
                    refusal.public_message(),
                    log.display()
                );
            }
        },
    };
    let planned: Vec<LeafEstimate> = leaves.iter().map(|l| l.estimate).collect();
    let entries: u64 = planned.iter().map(|e| e.established + e.assumed).sum();
    let agg = cutter::aggregator_estimate(planned.len() as u64, entries);
    for line in cutter::describe("split plan", &planned, &agg, &budgets) {
        eprintln!("{line}");
    }

    eprintln!(
        "native check of {} leaf run(s), {} at a time; details in {} (private)",
        planned.len(),
        a.jobs,
        a.dir.display()
    );
    let children = crate::leaf::Children {
        exe: std::env::current_exe()?,
        root: a.dir.to_path_buf(),
        heap_limit: if a.enforce_heap { a.guest_heap } else { 0 },
        limit: a.limit,
        corrupt: a.corrupt_leaf,
    };
    let job = Job {
        guest_export: a.guest_export,
        tree: a.tree,
        request: a.request,
        table: &built.table,
        model: &built.model,
        budgets: &budgets,
        position_of: &built.position_of,
        keys: &built.keys,
        jobs: a.jobs,
        // The profile run above is the unsplit check, and it accepted this proof.
        move_cuts: true,
    };
    let checked = check(&job, leaves, &children).map_err(|f| match f.private {
        Some(private) => {
            let log = private_log("failure.log", &private);
            anyhow::anyhow!(
                "{}; details in {} (private). Nothing was proved",
                f.public,
                log.display()
            )
        }
        None => anyhow::anyhow!("{}. Nothing was proved", f.public),
    })?;
    ensure!(
        checked.statement.encode() == a.expected.encode(),
        "the leaves and the aggregator accept the proof, but for a different statement than the \
         challenge's. Nothing was proved"
    );
    std::fs::write(a.dir.join(AGG_REQUEST), checked.request.encode())?;
    std::fs::write(
        a.dir.join(PLAN),
        serde_json::to_string_pretty(&checked.plan_json())? + "\n",
    )?;
    for note in &checked.notes {
        eprintln!("note: {note}");
    }
    for line in cutter::describe(
        "split as checked natively",
        &checked.costs(),
        &checked.aggregator(),
        &budgets,
    ) {
        eprintln!("{line}");
    }
    Ok(checked)
}

/// The aggregator's input, and the plan as it ended, under `private/split/`.
pub const AGG_REQUEST: &str = "agg-request.bin";
pub const PLAN: &str = "plan.json";

#[cfg(test)]
mod tests;
