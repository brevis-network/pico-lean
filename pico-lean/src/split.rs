//! A proof checked in several parts: every leaf's check, natively and then by its guest in the
//! emulator, and the aggregator's walk over the leaves' lists.
//!
//! This is the precheck of a split proof. The leaves are the cutter's; each is built from the
//! unsplit guest export and run through the leaf check, the code the leaf guest runs, and then
//! through the leaf guest itself in the emulator, which counts its global rows. A leaf that
//! does not fit is cut again. Then the aggregator's function, the code the aggregator guest
//! runs, walks the leaves' lists.
//!
//! Where the proofs are made later, nothing is built again: a leaf's four input vectors are
//! the files its check left in its directory (a second build would draw another salt and
//! match no record), its committed bytes must be the record stored beside them, and the
//! aggregator guest is given `Checked::request`.

use std::{
    collections::HashSet,
    ops::Range,
    path::{Path, PathBuf},
    sync::Mutex,
    time::Duration,
};

use sha2::{Digest, Sha256};

use crate::{
    advice::Kind,
    cutter::{self, Budgets, CostModel, Leaf, LeafEstimate, Table},
    leaf::{Counted, Counter, LeafInput, Outcome, Runner},
    rows,
    stmt::{
        self, AggRequest, GuestRequest, LeafChecked, LeafProgram, PublicEnvTree, PublicStatement,
    },
};

/// Callback invoked before each round of emulator row counting on accepted leaves, with the
/// units of every leaf of the plan as it stands: a leaf that was cut in two is two of them.
pub type OnCountingStart<'a> = &'a (dyn Fn(&[Range<usize>]) -> anyhow::Result<()> + Sync);

/// Callback invoked immediately as each accepted leaf finishes emulator row counting within the
/// proof's global-row limit.
pub type OnReadyLeaf<'a> = &'a (dyn Fn(&Range<usize>, &Counted) -> anyhow::Result<()> + Sync);

/// What a split check works on.
pub struct Job<'a> {
    /// The unsplit guest export, as NDJSON.
    pub guest_export: &'a [u8],
    pub tree: &'a PublicEnvTree,
    pub request: &'a GuestRequest,
    pub table: &'a Table,
    pub model: &'a CostModel,
    pub budgets: &'a Budgets,
    /// The name keys of every unit's declarations, by the unit's index in the table.
    pub keys: &'a [Vec<Vec<u8>>],
    /// Leaf checks to run at once.
    pub jobs: usize,
    /// Runs the guest of every leaf whose native check passed in the emulator, for the exact
    /// global row count of its run. Without it no leaf guest is run, and a leaf's global rows
    /// stay an estimate.
    pub counter: Option<&'a dyn Counter>,
    /// Optional hook called before Stage B (`counter.count`) of a round begins on accepted leaves,
    /// after Stage A native checks have passed.
    pub on_counting_start: Option<OnCountingStart<'a>>,
    /// Optional hook called immediately as each leaf finishes `counter.count` with
    /// `counted.rows <= budgets.row_limit`, allowing GPU leaf proving to overlap with the
    /// remaining CPU leaf emulations.
    pub on_ready_leaf: Option<OnReadyLeaf<'a>>,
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
    /// What the leaf's guest did in the emulator, when it was run there.
    pub counted: Option<Counted>,
    pub checked: LeafChecked,
    /// Whether the leaf was given everything its units reach, because its check did not pass
    /// with only what the profile saw its checks look up. Not expected of any leaf: see
    /// [`Checked::refused_when_reduced`].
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
    /// The declaration that alone does not fit one proof, where that is why: it gets the
    /// prompt to rewrite it.
    pub alone: Option<String>,
}

impl Failure {
    fn new(public: impl Into<String>) -> Self {
        Failure {
            public: public.into(),
            private: None,
            alone: None,
        }
    }

    fn with(public: impl Into<String>, private: impl Into<String>) -> Self {
        Failure {
            public: public.into(),
            private: Some(private.into()),
            alone: None,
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
/// the split checker's identity. Natively nothing compares the id with a program, so it is
/// zeros here; the checker identity is the real one, which makes the native statement the one
/// the aggregator guest will commit.
pub fn native_programs() -> [LeafProgram; 1] {
    [LeafProgram {
        leaf_id: [0; 8],
        checker_id: stmt::checker_id_split(),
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
    done: Option<(LeafChecked, Option<Measured>, Option<Counted>)>,
    whole_reach: bool,
}

/// What one run of a leaf came to, with the failed declaration already placed.
struct Ran {
    outcome: Outcome,
    export_bytes: u64,
    /// The name of the declaration whose check did not return.
    at: Option<String>,
    /// The leaf was run a second time, with everything its units reach.
    whole_reach: bool,
    /// The leaf's guest in the emulator, when the native check passed and a counter is there.
    counted: Option<Counted>,
}

/// The name keys of the declarations the leaf of `units` is given beside its own: those of the
/// units its checks looked up in the profile run, of the units that hold a kernel-special name
/// (the checker reads those names from the export without a lookup) and, in the leaf that
/// establishes the target, of the units the target's statement reaches. `None` when leaves are
/// given everything their units reach.
pub fn wanted(job: &Job<'_>, units: &Range<usize>) -> Option<HashSet<Vec<u8>>> {
    let t = job.table;
    if !t.by_lookups {
        return None;
    }
    let mut wanted = HashSet::new();
    for &special in &t.always {
        wanted.extend(job.keys[special as usize].iter().cloned());
    }
    for &unit in &t.private[units.clone()] {
        let statement = t.target.as_ref().filter(|(target, _)| *target == unit);
        let statement = statement.map_or(&[][..], |(_, reached)| reached);
        for &given in t.units[unit as usize].lookups.iter().chain(statement) {
            wanted.extend(job.keys[given as usize].iter().cloned());
        }
    }
    Some(wanted)
}

struct SliceLimiter {
    slots: Mutex<usize>,
    freed: std::sync::Condvar,
}

impl SliceLimiter {
    fn new(limit: usize) -> Self {
        Self {
            slots: Mutex::new(limit.max(1)),
            freed: std::sync::Condvar::new(),
        }
    }

    fn run<T>(&self, f: impl FnOnce() -> T) -> T {
        struct Guard<'a>(&'a SliceLimiter);
        impl Drop for Guard<'_> {
            fn drop(&mut self) {
                *self.0.slots.lock().unwrap() += 1;
                self.0.freed.notify_one();
            }
        }
        let mut free = self.slots.lock().unwrap();
        while *free == 0 {
            free = self.freed.wait(free).unwrap();
        }
        *free -= 1;
        drop(free);
        let _guard = Guard(self);
        f()
    }
}

/// Native Stage A result of one leaf. The sliced `LeafInput` buffer is persisted to the leaf's
/// directory by `runner.run` and dropped immediately when `run_native_one` returns so Stage B
/// holds no duplicate per-leaf export or witness buffers in host RAM.
struct NativeRan {
    outcome: Outcome,
    export_bytes: u64,
    at: Option<String>,
    whole_reach: bool,
}

fn run_native_one(
    job: &Job<'_>,
    slicer: &stmt::pubenv::LeafSlicer<'_>,
    slice_limiter: &SliceLimiter,
    runner: &dyn Runner,
    units: &Range<usize>,
) -> Result<NativeRan, Failure> {
    let build = |wanted: Option<&HashSet<Vec<u8>>>| {
        slice_limiter
            .run(|| LeafInput::build_from_slicer(slicer, job.request, units.clone(), wanted))
    };
    let wanted = wanted(job, units);
    let mut input = build(wanted.as_ref())?;
    let mut outcome = runner.run(units, &input)?;
    // The leaf's check on its reduced input is the gate: the guest will run the same check on
    // the same bytes. The reduced input holds every declaration each of the leaf's checks
    // looked up in the profile run, and every kernel-special declaration the unsplit export
    // holds, so each check starts from what it started from there, performs the same
    // computation and passes. Should one be refused all the same, the leaf is tried with
    // everything its units reach, and the run says so.
    let mut whole_reach = false;
    if wanted.is_some() && matches!(outcome, Outcome::Refused { .. }) {
        let whole = build(None)?;
        match runner.run(units, &whole)? {
            again @ Outcome::Accepted { .. } => {
                (input, outcome, whole_reach) = (whole, again, true);
            }
            // The larger input does not fit the leaf guest's heap. That is not a refusal of
            // the proof: the leaf is cut in two, and each half is tried reduced first.
            again @ Outcome::OutOfHeap { .. } => (input, outcome) = (whole, again),
            _ => {}
        }
    }
    let at = match &outcome {
        Outcome::OutOfHeap { at } | Outcome::Refused { at, .. } => *at,
        _ => None,
    };
    let at = at.and_then(|index| input.name_at(index));
    let export_bytes = input.export.len() as u64;
    Ok(NativeRan {
        outcome,
        export_bytes,
        at,
        whole_reach,
    })
}

/// Maximum leaves actively slicing their binary input at the same instant, bounding transient
/// remapping buffers while checked / emulated leaves proceed concurrently.
pub const MOST_SLICES_AT_ONCE: usize = 8;

/// The most leaves that are checked and emulated at once, whatever `Job::jobs` asks for.
/// Slicing itself is bounded separately by [`MOST_SLICES_AT_ONCE`], while emulation concurrency is
/// further bounded by host RAM (see [`crate::rows::emulation_gib`]).
pub const MOST_LEAVES_AT_ONCE: usize = 32;

/// Run the leaves at `pending`, `job.jobs` at a time and never more than
/// [`MOST_LEAVES_AT_ONCE`]; results in the order of `pending`.
///
/// Executed in two stages per round:
/// 1. **Stage A (native check)**: slices and runs `runner.run` across `pending` first. Because
///    native leaf checks complete in seconds, any refusal or crash ends the run immediately before
///    spending minutes in the emulator or warming GPU leaf workers.
/// 2. **Stage B (emulator row counting)**: runs `counter.count` in post-slice LPT order across
///    accepted leaves, invoking `job.on_ready_leaf` immediately as each settled leaf
///    (`counted.rows <= budgets.row_limit`) finishes so GPU proving can overlap with the remaining
///    CPU leaf counts.
fn run_pending(
    job: &Job<'_>,
    slicer: &stmt::pubenv::LeafSlicer<'_>,
    runner: &dyn Runner,
    slots: &[Slot],
    pending: &[usize],
) -> Vec<Option<Result<Ran, Failure>>> {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    let at_once = job
        .jobs
        .min(MOST_LEAVES_AT_ONCE)
        .clamp(1, pending.len().max(1));
    let mut dispatch: Vec<usize> = (0..pending.len()).collect();
    if at_once > 1 && dispatch.len() > 1 {
        dispatch.sort_by(|&a, &b| {
            slots[pending[b]]
                .estimate
                .cycles
                .cmp(&slots[pending[a]].estimate.cycles)
                .then_with(|| a.cmp(&b))
        });
    }
    let slice_limiter = SliceLimiter::new(MOST_SLICES_AT_ONCE);
    let next = AtomicUsize::new(0);
    let over = AtomicBool::new(false);
    let stage_a: Vec<Mutex<Option<Result<NativeRan, Failure>>>> =
        pending.iter().map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..at_once {
            scope.spawn(|| loop {
                if over.load(Ordering::Relaxed) {
                    break;
                }
                let step = next.fetch_add(1, Ordering::Relaxed);
                let Some(&k) = dispatch.get(step) else { break };
                let slot = pending[k];
                let ran = run_native_one(job, slicer, &slice_limiter, runner, &slots[slot].units);
                let ends_the_run = match &ran {
                    Ok(ran) => matches!(
                        ran.outcome,
                        Outcome::Refused { .. } | Outcome::Crashed { .. }
                    ),
                    Err(_) => true,
                };
                if ends_the_run {
                    over.store(true, Ordering::Relaxed);
                }
                *stage_a[k].lock().unwrap() = Some(ran);
            });
        }
    });

    let native_results: Vec<Option<Result<NativeRan, Failure>>> = stage_a
        .into_iter()
        .map(|r| r.into_inner().unwrap())
        .collect();

    let into_uncounted = |items: Vec<Option<Result<NativeRan, Failure>>>| {
        items
            .into_iter()
            .map(|opt| {
                opt.map(|res| {
                    res.map(|n| Ran {
                        outcome: n.outcome,
                        export_bytes: n.export_bytes,
                        at: n.at,
                        whole_reach: n.whole_reach,
                        counted: None,
                    })
                })
            })
            .collect()
    };

    let Some(counter) = job.counter else {
        return into_uncounted(native_results);
    };
    if over.load(Ordering::Relaxed) {
        return into_uncounted(native_results);
    }

    // Collect accepted leaves for Stage B, ordered by post-slice measured cycles (LPT) when
    // parallelized so the heaviest leaf emulations start first.
    let mut to_count: Vec<(usize, u64)> = native_results
        .iter()
        .enumerate()
        .filter_map(|(k, opt)| match opt.as_ref()?.as_ref().ok()? {
            NativeRan {
                outcome: Outcome::Accepted { measured, .. },
                export_bytes,
                ..
            } => {
                let cycles = measured.map_or(slots[pending[k]].estimate.cycles, |m| {
                    let (bytes, requests) = m.checks();
                    job.model
                        .cycles_with_steps(*export_bytes, bytes, requests, m.eval_steps)
                });
                Some((k, cycles))
            }
            _ => None,
        })
        .collect();
    if to_count.is_empty() {
        return into_uncounted(native_results);
    }
    if at_once > 1 && to_count.len() > 1 {
        to_count.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    }
    if let Some(on_start) = job.on_counting_start {
        let plan: Vec<Range<usize>> = slots.iter().map(|slot| slot.units.clone()).collect();
        if let Err(e) = on_start(&plan) {
            let first = to_count[0].0;
            let mut out = into_uncounted(native_results);
            out[first] = Some(Err(Failure::from(e)));
            return out;
        }
    }

    let count_records: Vec<Option<Vec<u8>>> = native_results
        .iter()
        .map(|opt| match opt.as_ref()?.as_ref().ok()? {
            NativeRan {
                outcome: Outcome::Accepted { checked, .. },
                ..
            } => Some(checked.record.encode().to_vec()),
            _ => None,
        })
        .collect();

    let count_results: Vec<Mutex<Option<Result<Counted, Failure>>>> =
        pending.iter().map(|_| Mutex::new(None)).collect();
    let next_count = AtomicUsize::new(0);
    let count_workers = at_once.min(to_count.len());
    std::thread::scope(|scope| {
        for _ in 0..count_workers {
            scope.spawn(|| loop {
                if over.load(Ordering::Relaxed) {
                    break;
                }
                let step = next_count.fetch_add(1, Ordering::Relaxed);
                let Some(&(k, _)) = to_count.get(step) else {
                    break;
                };
                let Some(record_bytes) = count_records[k].as_deref() else {
                    continue;
                };
                let units = &slots[pending[k]].units;
                // Multi-unit leaves that cross `row_limit` will be re-cut without using their
                // full final row count, so stop snapshot replay as soon as overflow is observed;
                // single-unit leaves run to completion so the refusal reports the declaration's
                // exact row and cycle count.
                let stop_over = (units.len() >= 2).then_some(job.budgets.row_limit);
                let count_res = counter.count_with_limit(units, record_bytes, stop_over);
                let outcome = match count_res {
                    Ok(counted) => {
                        if counted.rows <= job.budgets.row_limit {
                            if let Some(on_ready) = job.on_ready_leaf {
                                if let Err(e) = on_ready(units, &counted) {
                                    over.store(true, Ordering::Relaxed);
                                    *count_results[k].lock().unwrap() = Some(Err(Failure::from(e)));
                                    continue;
                                }
                            }
                        } else if cutter::halve(job.table, job.model, units).is_none() {
                            // A single-unit leaf over `row_limit` cannot be cut further: stop
                            // starting new emulations while keeping `Ok(counted)` so the round
                            // loop reports the exact single-declaration refusal.
                            over.store(true, Ordering::Relaxed);
                        }
                        Ok(counted)
                    }
                    Err(e) => {
                        over.store(true, Ordering::Relaxed);
                        Err(Failure::with(
                            "a leaf's guest, run in the emulator on the input its native check \
                             accepted, did not end as that check did",
                            format!("the leaf of units {}..{}: {e:#}", units.start, units.end),
                        ))
                    }
                };
                *count_results[k].lock().unwrap() = Some(outcome);
            });
        }
    });

    native_results
        .into_iter()
        .zip(count_results)
        .map(|(nat_opt, cnt_mutex)| {
            let cnt_opt = cnt_mutex.into_inner().unwrap();
            let nat_res = nat_opt?;
            match nat_res {
                Err(f) => Some(Err(f)),
                Ok(n) => match (&n.outcome, cnt_opt) {
                    (Outcome::Accepted { .. }, Some(Ok(counted))) => Some(Ok(Ran {
                        outcome: n.outcome,
                        export_bytes: n.export_bytes,
                        at: n.at,
                        whole_reach: n.whole_reach,
                        counted: Some(counted),
                    })),
                    (Outcome::Accepted { .. }, Some(Err(f))) => Some(Err(f)),
                    // Accepted in Stage A, but Stage B stopped early because another leaf ended
                    // the run: leave unstarted (`None`), matching single-stage `run_pending`.
                    (Outcome::Accepted { .. }, None) => None,
                    _ => Some(Ok(Ran {
                        outcome: n.outcome,
                        export_bytes: n.export_bytes,
                        at: n.at,
                        whole_reach: n.whole_reach,
                        counted: None,
                    })),
                },
            }
        })
        .collect()
}

/// The name of the first declaration of the private unit at `position`. Private.
fn unit_name<'a>(job: &Job<'a>, position: usize) -> &'a str {
    &job.table.units[job.table.private[position] as usize].name
}

/// Rounds of leaf checks before the run gives up: a round either finishes or cuts a leaf in
/// two, so there are never more rounds than units.
fn max_rounds(units: usize) -> usize {
    units + 2
}

/// Pre-indexed [`stmt::pubenv::LeafSlicer`] and static [`crate::table::PreBuilt`] graph built
/// from `guest_export` once, in parallel with `pico-lean __profile`.
pub struct Prepared<'a> {
    slicer: stmt::pubenv::LeafSlicer<'a>,
    pre_table: crate::table::PreBuilt,
}

impl<'a> Prepared<'a> {
    pub fn build(
        guest_export: &'a [u8],
        tree: &'a PublicEnvTree,
        target: &str,
    ) -> anyhow::Result<Self> {
        let slicer = stmt::pubenv::LeafSlicer::new(guest_export, tree)?;
        let pre_table = crate::table::PreBuilt::new(
            guest_export,
            slicer.analysis(),
            slicer.private_units(),
            target,
        )?;
        Ok(Self { slicer, pre_table })
    }
}

/// A speculative `__profile` run executed in a temporary directory while `--split auto` precheck
/// was still running.
pub struct SpeculativeProfile {
    pub _scratch: tempfile::TempDir,
    pub profile_path: PathBuf,
    pub log_path: PathBuf,
    pub result: anyhow::Result<crate::profile::Profile>,
}

/// Check the split `cut` of the job's proof: every leaf through `runner`, then the aggregator.
///
/// A leaf over the leaf guest's heap, or over the row limit, is cut in two near the middle of
/// its check work and both halves are run. Over the row limit is what the emulator counted
/// where `job.counter` runs the leaf's guest, and nothing else: an estimate neither cuts such
/// a leaf nor refuses a declaration. Without a counter it is the high end of the estimate from
/// what the native check measured. A leaf whose check is refused ends the run: a checked
/// theorem counts as an axiom from then on in the single run and in every leaf alike, so
/// whether a proof is accepted does not depend on where it is cut, and no other cut would pass.
pub fn check(job: &Job<'_>, cut: Vec<Leaf>, runner: &dyn Runner) -> Result<Checked, Failure> {
    let slicer =
        stmt::pubenv::LeafSlicer::new(job.guest_export, job.tree).map_err(anyhow::Error::from)?;
    check_with_slicer(job, &slicer, cut, runner)
}

fn check_with_slicer(
    job: &Job<'_>,
    slicer: &stmt::pubenv::LeafSlicer<'_>,
    cut: Vec<Leaf>,
    runner: &dyn Runner,
) -> Result<Checked, Failure> {
    let mut slots: Vec<Slot> = cut
        .into_iter()
        .map(|l| Slot {
            units: l.units,
            estimate: l.estimate,
            done: None,
            whole_reach: false,
        })
        .collect();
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
        let ran = run_pending(job, slicer, runner, &slots, &pending);
        // From the last leaf to the first, so that cutting one in two moves no leaf that is
        // still to be looked at.
        for (&i, result) in pending.iter().zip(ran).rev() {
            // A leaf that was not started: another one has ended the run, and its result
            // comes up in this loop.
            let Some(result) = result else { continue };
            let Ran {
                outcome,
                export_bytes,
                at,
                whole_reach,
                counted,
            } = result?;
            slots[i].whole_reach |= whole_reach;
            let units = slots[i].units.clone();
            let halves = || {
                cutter::halve(job.table, job.model, &units)
                    .map(|p| [slot(units.start..p), slot(p..units.end)])
            };
            let failed_at = || match &at {
                Some(name) => format!("the declaration being checked: {name}"),
                None => "no declaration was being checked".to_string(),
            };
            let alone = |public: String| {
                let name = unit_name(job, units.start);
                Failure {
                    alone: Some(name.to_string()),
                    ..Failure::with(public, format!("the declaration: {name}"))
                }
            };
            match outcome {
                Outcome::Accepted { checked, measured } => {
                    let measured = measured.map(|m| {
                        let (bytes, requests) = m.checks();
                        let loading = job.model.loading(export_bytes);
                        let cycles =
                            loading + job.model.checking_with_steps(bytes, requests, m.eval_steps);
                        Measured {
                            export_bytes,
                            cycles,
                            loading,
                            heap: m.heap_peak,
                            rows: job.model.rows.estimate(
                                cycles,
                                m.heap_peak,
                                job.budgets.chunk_log2,
                            ),
                        }
                    });
                    let limit = job.budgets.row_limit;
                    match (counted, measured, halves()) {
                        // The emulator's count is exact, and it decides.
                        (Some(c), _, Some(two)) if c.rows > limit => {
                            notes.push(format!(
                                "a leaf took {} of the limit of global rows in the emulator \
                                 and was cut in two",
                                rows::percent(c.rows, limit)
                            ));
                            slots.splice(i..=i, two);
                        }
                        (Some(c), _, None) if c.rows > limit => {
                            return Err(alone(format!(
                                "one private declaration alone takes {} units of global rows \
                                 in the emulator ({} cycles), and one proof has {limit}: no \
                                 cut helps",
                                c.rows,
                                crate::prove::millions(c.cycles)
                            )));
                        }
                        // No count: the estimate from what the native check measured cuts a
                        // leaf while it can be cut, and refuses nothing.
                        (None, Some(m), Some(two)) if m.rows.high > limit => {
                            notes.push(
                                "a leaf estimated over the limit of global rows was cut in two"
                                    .to_string(),
                            );
                            slots.splice(i..=i, two);
                        }
                        _ => slots[i].done = Some((*checked, measured, counted)),
                    }
                }
                Outcome::OutOfHeap { .. } => match halves() {
                    Some(two) => {
                        notes.push(
                            "a leaf ran out of guest heap in its native check and was cut in two"
                                .to_string(),
                        );
                        slots.splice(i..=i, two);
                    }
                    None => {
                        return Err(alone(format!(
                            "one private declaration alone needs more than the {} MiB of guest \
                             heap a leaf has: no cut helps",
                            job.budgets.heap_alone >> 20
                        )));
                    }
                },
                Outcome::Refused { why, .. } => {
                    return Err(Failure::with(
                        format!(
                            "the check of leaf {} of {} did not pass",
                            i + 1,
                            slots.len()
                        ),
                        format!("{why}; {}", failed_at()),
                    ));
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
            let (checked, measured, counted) = s.done.expect("every leaf is done");
            LeafDone {
                units: s.units,
                estimate: s.estimate,
                measured,
                counted,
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
    /// The leaves, counted from 1, whose check did not pass on the reduced input and passed
    /// with everything their units reach. None is expected: a check that finds every
    /// declaration it found in the profile run, in an export with the same special names,
    /// performs the same computation. One that turns up costs its leaf the reduction and
    /// nothing else: the proof is checked on the larger input.
    pub fn refused_when_reduced(&self) -> Vec<usize> {
        let fell_back = |(i, l): (usize, &LeafDone)| l.whole_reach.then_some(i + 1);
        self.leaves
            .iter()
            .enumerate()
            .filter_map(fell_back)
            .collect()
    }

    /// For the terminal: how many of the leaves' inputs were reduced, and which were not.
    pub fn reduction_summary(&self) -> String {
        let n = self.leaves.len();
        let refused = self.refused_when_reduced();
        if !self.by_lookups {
            format!("0 of {n} leaf input(s) reduced: each holds everything its declarations reach")
        } else if refused.is_empty() {
            format!(
                "{n} of {n} leaf input(s) reduced to what their checks look up; 0 refused when \
                 reduced"
            )
        } else {
            let which: Vec<String> = refused.iter().map(|i| i.to_string()).collect();
            format!(
                "{} of {n} leaf input(s) reduced to what their checks look up; {} refused when \
                 reduced (leaf {}) and checked with everything their declarations reach \
                 instead. The proof is checked all the same: such a leaf only loads more than \
                 it needs",
                n - refused.len(),
                refused.len(),
                which.join(", ")
            )
        }
    }

    /// For the terminal: what the leaves' guests did in the emulator, when they were run there.
    /// One line per leaf with its cycles, chunks and exact global row count, then the highest
    /// share of the limit and how the cycles compare with the prediction. No private name.
    pub fn emulated_lines(&self, row_limit: u64) -> Vec<String> {
        use crate::prove::millions;
        let counted: Vec<(usize, &LeafDone, Counted)> = self
            .leaves
            .iter()
            .enumerate()
            .filter_map(|(i, l)| Some((i, l, l.counted?)))
            .collect();
        let Some(highest) = counted.iter().map(|(_, _, c)| c.rows).max() else {
            return Vec::new();
        };
        let mut out = vec![format!(
            "leaf guests run in the emulator (no proof): {} of {}",
            counted.len(),
            self.leaves.len()
        )];
        // True cycles over predicted ones, in percent.
        let mut spread: Option<(f64, f64)> = None;
        for (i, leaf, c) in &counted {
            out.push(format!(
                "  leaf {}: {} cycles in {} chunk(s), global rows {} of {row_limit} ({})",
                i + 1,
                millions(c.cycles),
                c.chunks,
                c.rows,
                rows::percent(c.rows, row_limit)
            ));
            let predicted = leaf.measured.map_or(leaf.estimate.cycles, |m| m.cycles);
            if predicted > 0 {
                let over = (c.cycles as f64 / predicted as f64 - 1.0) * 100.0;
                let (low, high) = spread.unwrap_or((over, over));
                spread = Some((low.min(over), high.max(over)));
            }
        }
        let cycles = spread.map_or(String::new(), |(low, high)| {
            format!("; cycles from {low:+.1}% to {high:+.1}% against the prediction")
        });
        out.push(format!(
            "  the most global rows of a leaf: {} of the limit{cycles}",
            rows::percent(highest, row_limit)
        ));
        out
    }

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
                    "refused_when_reduced": l.whole_reach,
                    "public": l.estimate.public,
                    "estimated": {
                        "export_bytes": l.estimate.export_bytes,
                        "cycles": l.estimate.cycles,
                        "loading_cycles": l.estimate.loading,
                        "heap": l.estimate.heap,
                        "stack": l.estimate.stack,
                    },
                    "emulated": l.counted.map(|c| serde_json::json!({
                        "cycles": c.cycles,
                        "chunks": c.chunks,
                        "global_rows": c.rows,
                        "gpu_mem": crate::leaf::tier_gb(c.tier),
                    })),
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
            "leaves_refused_when_reduced": self.refused_when_reduced().len(),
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
    /// Runs every leaf's guest in the emulator once its native check has passed (see
    /// [`Job::counter`]).
    pub counter: Option<&'a dyn Counter>,
    /// Optional hook called before Stage B (`counter.count`) of a round begins on accepted leaves.
    pub on_counting_start: Option<OnCountingStart<'a>>,
    /// Optional hook called immediately as each settled leaf (`counted.rows <= row_limit`)
    /// finishes `counter.count`.
    pub on_ready_leaf: Option<OnReadyLeaf<'a>>,
    /// Testing: start a new leaf at each of these positions, whatever the budgets say.
    pub cuts: Option<Vec<usize>>,
    /// Testing: flip a byte of the witness of the leaf that starts at this position.
    pub corrupt_leaf: Option<usize>,
    /// Testing: override `rows::LIMIT` for per-leaf global-row planning and refusal.
    pub row_limit: Option<u64>,
}

/// A native stack depth worth a warning: the guest's stack is 8 MiB, and its frames are not the
/// host's.
const DEEP_STACK: u64 = 4 << 20;

/// Fail if a leaf under `dir` (`private/split/` of an output directory) already has its proof.
/// Every `prove` removes the split an earlier run stored in `dir`, and a leaf proof is hours of
/// work: whoever is about to remove it asks here first. The error names the two ways on.
pub fn refuse_over_leaf_proofs(dir: &Path) -> anyhow::Result<()> {
    use anyhow::Context;
    let leaves = match std::fs::read_dir(dir) {
        Ok(leaves) => leaves,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e).with_context(|| format!("cannot read `{}`", dir.display())),
    };
    let proved = leaves
        .filter_map(Result::ok)
        .filter(|leaf| leaf.file_name().to_string_lossy().starts_with("leaf-"))
        .filter(|leaf| leaf.path().join(crate::splitprove::ROOT).is_file())
        .count();
    // `dir` is `<OUT>/private/split`.
    let out = dir.parent().and_then(Path::parent);
    let out = out.filter(|out| !out.as_os_str().is_empty());
    let out = out.map_or("<OUT>".to_string(), |out| out.display().to_string());
    if proved != 0 {
        return Err(Kind::LeafProofsKept.of(anyhow::anyhow!(
            "`{}` holds the proof of {proved} leaf(s) from an earlier run, and a new `prove` on \
             this directory would delete them. Nothing was changed. `pico-lean prove-leaf \
             {out}{}` goes on with the leaves not yet proved. To prove anew, give another --out \
             or remove `{}`",
            dir.display(),
            crate::prove::gpu_flag(),
            dir.display()
        )));
    }
    Ok(())
}

/// Remove `dir` with the split an earlier run stored in it. A `prove` does this once it is
/// past the checks that need no build and has taken `public/` over, whatever it goes on to do:
/// the stored split was checked for the project as it was then, and
/// `prove-leaf` and `aggregate`, which work on what is stored, are to find the split of the
/// last `prove` or none. Refused while a leaf there has its proof.
pub fn forget(dir: &Path) -> anyhow::Result<()> {
    use anyhow::Context;
    refuse_over_leaf_proofs(dir)?;
    match std::fs::remove_dir_all(dir) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
            Err(e).with_context(|| format!("cannot clear `{}`", dir.display()))
        }
        _ => Ok(()),
    }
}

/// Empty `dir` for a new plan: nothing of an earlier split is reused, since its leaves were cut
/// for another proof or budget. Refused while a leaf there has its proof.
fn clear(dir: &Path) -> anyhow::Result<()> {
    use anyhow::Context;
    forget(dir)?;
    crate::leaf::private_dir(dir).with_context(|| format!("cannot create `{}`", dir.display()))
}

/// For the terminal, before the leaves are checked: how many there are and how many are in
/// work at once, which is what [`run_pending`] allows and not what was asked for.
fn checks_line(leaves: usize, jobs: usize, emulated: bool, dir: &Path) -> String {
    format!(
        "native check of {leaves} leaf run(s), {} at a time{}; details in {} (private)",
        jobs.clamp(1, MOST_LEAVES_AT_ONCE),
        if emulated {
            ", then each leaf's guest in the emulator for its exact global rows"
        } else {
            ""
        },
        dir.display()
    )
}

/// The split precheck of `pico-lean prove`: profile the unsplit check, cut, check every leaf
/// and the aggregator natively, and require the expected statement. Reuses an optional
/// speculative profile and pre-indexed [`Prepared`] built while `--split auto` precheck was
/// running; otherwise builds [`Prepared`] concurrently with `pico-lean __profile`.
pub fn run<'a>(
    a: &RunArgs<'a>,
    spec_profile: Option<SpeculativeProfile>,
    spec_prepared: Option<anyhow::Result<Prepared<'a>>>,
) -> anyhow::Result<Checked> {
    clear(a.dir)?;
    eprintln!("native check with a profile of every private declaration (nanoda, same checker as the guest)");
    let dst_profile = a.dir.join("profile.txt");
    let dst_log = a.dir.join("profile.log");
    let (profile_res, prepared_res) = match (spec_profile, spec_prepared) {
        (Some(spec), Some(prep)) => {
            let _ = std::fs::copy(&spec.log_path, &dst_log);
            let _ = std::fs::copy(&spec.profile_path, &dst_profile);
            let _ = std::fs::copy(
                crate::profile::lookups_path(&spec.profile_path),
                crate::profile::lookups_path(&dst_profile),
            );
            let rewritten = spec.result.map_err(|e| {
                if let Some(rej) = e.downcast_ref::<crate::precheck::Rejected>() {
                    return anyhow::Error::new(crate::precheck::Rejected {
                        status: rej.status,
                        log: dst_log.clone(),
                        at: rej.at,
                    });
                }
                if crate::advice::kind_of(&e) == Kind::Timeout {
                    return Kind::Timeout.of(anyhow::anyhow!(
                        "the native check timed out after {} s and was stopped; details in {} (private). \
                         Nothing was proved. If the proof needs longer, raise --precheck-timeout <SECONDS>",
                        a.limit.as_secs(),
                        dst_log.display()
                    ));
                }
                e
            });
            (rewritten, Some(prep))
        }
        (None, Some(prep)) => {
            let prof = crate::profile::run(
                a.export_bin,
                a.request_bin,
                a.witness_bin,
                &dst_profile,
                &dst_log,
                a.limit,
                if a.enforce_heap { a.guest_heap } else { 0 },
            );
            (prof, Some(prep))
        }
        _ => std::thread::scope(|scope| {
            let prof_job = scope.spawn(|| {
                crate::profile::run(
                    a.export_bin,
                    a.request_bin,
                    a.witness_bin,
                    &dst_profile,
                    &dst_log,
                    a.limit,
                    if a.enforce_heap { a.guest_heap } else { 0 },
                )
            });
            let prep_job =
                scope.spawn(|| Prepared::build(a.guest_export, a.tree, &a.request.target));
            (prof_job.join().unwrap(), Some(prep_job.join().unwrap()))
        }),
    };
    let profile = profile_res.map_err(|e| one_declaration_over_heap(e, a))?;
    let children = crate::leaf::Children {
        exe: std::env::current_exe()?,
        root: a.dir.to_path_buf(),
        heap_limit: if a.enforce_heap { a.guest_heap } else { 0 },
        limit: a.limit,
        corrupt: a.corrupt_leaf,
    };
    run_profiled_with(a, &profile, prepared_res, &children)
}

/// The profile's stop at a declaration whose own check needs more than a leaf's whole heap, as
/// the split check reports a failure: the message without a name, and the declaration named in
/// `failure.log` (private). Any other error comes back as it is.
fn one_declaration_over_heap(e: anyhow::Error, a: &RunArgs<'_>) -> anyhow::Error {
    let Some(alone) = e.downcast_ref::<crate::precheck::OneDeclarationOverHeap>() else {
        return e;
    };
    let name = alone
        .at
        .and_then(|index| crate::leaf::declaration_name(a.guest_export, index));
    let Some(name) = name else {
        return e;
    };
    let log = a.dir.join("failure.log");
    match std::fs::write(&log, format!("the declaration: {name}\n")) {
        Ok(()) => Kind::OneDeclarationHeap.of_declaration(
            anyhow::anyhow!(
                "{e}; the declaration is named in {} (private)",
                log.display()
            ),
            &log,
            &name,
        ),
        Err(_) => e,
    }
}

/// [`run`] from the profile of the unsplit check on, with `runner` to check a leaf. The
/// statement is held to the Challenge's twice: the one the unsplit check returned, before
/// anything is cut, and the one the aggregator commits over the leaves, before anything of
/// the split is stored. Neither stands for the other: the first is of one run of the checker,
/// the second of the leaves that will be proved.
#[cfg(test)]
fn run_profiled(
    a: &RunArgs<'_>,
    profile: &crate::profile::Profile,
    runner: &dyn Runner,
) -> anyhow::Result<Checked> {
    run_profiled_with(a, profile, None, runner)
}

fn run_profiled_with<'a>(
    a: &RunArgs<'a>,
    profile: &crate::profile::Profile,
    prepared: Option<anyhow::Result<Prepared<'a>>>,
    runner: &dyn Runner,
) -> anyhow::Result<Checked> {
    use anyhow::{bail, ensure};

    use crate::prove::millions;
    let private_log = |name: &str, text: &str| -> PathBuf {
        let path = a.dir.join(name);
        // Best effort: the error that follows names the path either way.
        let _ = std::fs::write(&path, format!("{text}\n"));
        path
    };
    if profile.statement != a.expected.encode() {
        return Err(Kind::OtherStatement.of(anyhow::anyhow!(
            "the native check accepted the proof, but for a different statement than the \
             challenge's: the theorem's statement, the axiom whitelist or the public \
             environment does not match"
        )));
    }
    let (built, existing_slicer) = match prepared {
        Some(prep) => {
            let Prepared { slicer, pre_table } = prep.map_err(|e| {
                let log = private_log("table.log", &format!("{e:#}"));
                anyhow::anyhow!(
                    "the costs of the private declarations could not be tabulated; details in {} \
                     (private)",
                    log.display()
                )
            })?;
            let built = pre_table
                .finish(a.binary_len, profile, a.by_lookups)
                .map_err(|e| {
                    let log = private_log("table.log", &format!("{e:#}"));
                    anyhow::anyhow!(
                        "the costs of the private declarations could not be tabulated; details in {} \
                         (private)",
                        log.display()
                    )
                })?;
            (built, Some(slicer))
        }
        None => {
            let built = stmt::pubenv::private_units(a.guest_export, a.tree)
                .map_err(anyhow::Error::from)
                .and_then(|private| {
                    crate::table::build(
                        a.guest_export,
                        a.binary_len,
                        private,
                        profile,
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
            (built, None)
        }
    };
    let total_steps: u64 = profile.rows.iter().map(|r| r.eval_steps).sum();
    let unsplit_cycles = built.model.cycles_with_steps(
        a.binary_len,
        profile.bytes - profile.ready.bytes,
        profile.requests - profile.ready.requests,
        total_steps,
    );
    eprintln!(
        "estimate, in one run: guest heap {} of {} MiB; about {} cycles, {} of it loading",
        profile.heap_peak.div_ceil(1 << 20),
        a.guest_heap >> 20,
        millions(unsplit_cycles),
        millions(built.model.loading(a.binary_len))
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
        cycles: a.cycles.unwrap_or(u64::MAX),
        heap: a.heap_mib.map_or(
            a.guest_heap / 100 * cutter::DEFAULT_LEAF_HEAP_PERCENT,
            |mib| mib << 20,
        ),
        heap_alone: a.guest_heap,
        row_limit: a.row_limit.unwrap_or(rows::LIMIT),
        row_margin_percent: cutter::ROW_MARGIN_PERCENT,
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
            Err(refusal) => bail!(
                "this proof cannot be split: {}. Nothing was proved",
                refusal.public_message()
            ),
        },
    };
    let planned: Vec<LeafEstimate> = leaves.iter().map(|l| l.estimate).collect();
    let entries: u64 = planned.iter().map(|e| e.established + e.assumed).sum();
    let agg = cutter::aggregator_estimate(planned.len() as u64, entries);
    let units: Vec<usize> = leaves.iter().map(|l| l.units.len()).collect();
    let listed = cutter::Listed {
        units: &units,
        counted: false,
    };
    for line in cutter::describe("split plan", &planned, listed, &agg, &budgets) {
        eprintln!("{line}");
    }

    eprintln!(
        "{}",
        checks_line(planned.len(), a.jobs, a.counter.is_some(), a.dir)
    );
    let job = Job {
        guest_export: a.guest_export,
        tree: a.tree,
        request: a.request,
        table: &built.table,
        model: &built.model,
        budgets: &budgets,
        keys: &built.keys,
        jobs: a.jobs,
        counter: a.counter,
        on_counting_start: a.on_counting_start,
        on_ready_leaf: a.on_ready_leaf,
    };
    let checked = match &existing_slicer {
        Some(slicer) => check_with_slicer(&job, slicer, leaves, runner),
        None => check(&job, leaves, runner),
    }
    .map_err(|f| match f.private {
        Some(private) => {
            let log = private_log("failure.log", &private);
            let said = anyhow::anyhow!(
                "{}; details in {} (private). Nothing was proved",
                f.public,
                log.display()
            );
            match &f.alone {
                Some(name) => Kind::OneDeclarationLeaf.of_declaration(said, &log, name),
                None => said,
            }
        }
        None => anyhow::anyhow!("{}. Nothing was proved", f.public),
    })?;
    // The aggregator commits the single run's statement under the split checker's identity.
    if checked.statement != a.expected.clone().with_split_checker() {
        return Err(Kind::OtherStatement.of(anyhow::anyhow!(
            "the leaves and the aggregator accept the proof, but for a different statement \
             than the challenge's. Nothing was proved"
        )));
    }
    std::fs::write(a.dir.join(AGG_REQUEST), checked.request.encode())?;
    std::fs::write(a.dir.join(STATEMENT), checked.statement.encode())?;
    // The plan, with what a count of global rows was taken against: a count holds for a proof
    // at the same chunk size.
    let mut plan = checked.plan_json();
    plan["chunk_log2"] = budgets.chunk_log2.into();
    plan["row_limit"] = budgets.row_limit.into();
    std::fs::write(
        a.dir.join(PLAN),
        serde_json::to_string_pretty(&plan)? + "\n",
    )?;
    for note in &checked.notes {
        eprintln!("note: {note}");
    }
    eprintln!("{}", checked.reduction_summary());
    for line in checked.emulated_lines(budgets.row_limit) {
        eprintln!("{line}");
    }
    let units: Vec<usize> = checked.leaves.iter().map(|l| l.units.len()).collect();
    let listed = cutter::Listed {
        units: &units,
        counted: checked.leaves.iter().all(|l| l.counted.is_some()),
    };
    for line in cutter::describe(
        "split as checked natively",
        &checked.costs(),
        listed,
        &checked.aggregator(),
        &budgets,
    ) {
        eprintln!("{line}");
    }
    Ok(checked)
}

/// The aggregator's input, the statement it must commit (the one the Challenge implies, held
/// to it when the split was checked), and the plan as it ended, under `private/split/`.
pub const AGG_REQUEST: &str = "agg-request.bin";
pub const STATEMENT: &str = "statement.bin";
pub const PLAN: &str = "plan.json";

/// A checked split read back from `dir` (`private/split/`), as [`run`] left it: for proving a
/// leaf, or the aggregator, in an invocation of its own.
///
/// The files are not trusted to be the ones that were written. The lists are held to the
/// records, the aggregator's function is run on them again, and its statement must be the stored
/// one; a leaf whose files were changed gets another record, which no stored proof matches.
pub fn load(dir: &Path, chunk_log2: u8) -> anyhow::Result<Checked> {
    use anyhow::{ensure, Context};
    let read = |name: &str| {
        let path = dir.join(name);
        std::fs::read(&path).map_err(|e| match e.kind() {
            std::io::ErrorKind::NotFound => anyhow::anyhow!(
                "`{}`: no checked split here. A `prove` on this directory removes the split an \
                 earlier run stored, once it has found its project, and stores one of its own \
                 only where it checks the proof in several parts. Make one with `pico-lean \
                 prove ... --split always --execute-only`",
                path.display()
            ),
            _ => anyhow::Error::new(e).context(format!("`{}`", path.display())),
        })
    };
    let plan: serde_json::Value =
        serde_json::from_slice(&read(PLAN)?).with_context(|| format!("`{PLAN}`"))?;
    let stored = stmt::decode_agg_request(&read(AGG_REQUEST)?)?;
    let statement = PublicStatement::decode(&read(STATEMENT)?)?;
    let field = |v: &serde_json::Value, name: &str| v[name].as_u64().unwrap_or(0);
    let mut leaves = Vec::new();
    let listed = plan["leaves"]
        .as_array()
        .context("the plan lists no leaves")?;
    for (i, entry) in listed.iter().enumerate() {
        let units = match entry["units"].as_array().map(Vec::as_slice) {
            Some([start, end]) => {
                let bound = |v: &serde_json::Value| v.as_u64().context("a leaf's units");
                bound(start)? as usize..bound(end)? as usize
            }
            _ => anyhow::bail!("the plan gives a leaf no units"),
        };
        let checked = crate::leaf::read_result(&crate::leaf::leaf_dir(dir, &units))
            .with_context(|| format!("leaf {} of {}", i + 1, listed.len()))?;
        // What the leaf's native check measured, where it did.
        let costs = match &entry["measured"] {
            serde_json::Value::Null => &entry["estimated"],
            measured => measured,
        };
        let (cycles, heap) = (field(costs, "cycles"), field(costs, "heap"));
        leaves.push(LeafDone {
            units,
            estimate: LeafEstimate {
                export_bytes: field(costs, "export_bytes"),
                established: checked.established.len() as u64,
                assumed: checked.assumed.len() as u64,
                public: field(entry, "public"),
                cycles,
                loading: field(costs, "loading_cycles"),
                heap,
                rows: rows::NANODA_GUEST.estimate(cycles, heap, chunk_log2),
                stack: field(&entry["estimated"], "stack"),
            },
            measured: None,
            // What the leaf's run in the emulator counted, as the plan recorded it. The step
            // that proves a leaf reads the count kept in the leaf's directory, not this.
            counted: entry["emulated"].as_object().map(|e| Counted {
                cycles: e["cycles"].as_u64().unwrap_or(0),
                chunks: e["chunks"].as_u64().unwrap_or(0) as u32,
                rows: e["global_rows"].as_u64().unwrap_or(0),
                // A plan written before the field is of the 32 GB tier, as its counts are.
                tier: e
                    .get("gpu_mem")
                    .and_then(serde_json::Value::as_u64)
                    .and_then(crate::leaf::tier_of_gb)
                    .unwrap_or(pico_vm::emulator::riscv::record::GpuMemoryTier::Tier32GB),
            }),
            checked,
            whole_reach: entry["refused_when_reduced"].as_bool().unwrap_or(false),
        });
    }
    let checked: Vec<LeafChecked> = leaves.iter().map(|l| l.checked.clone()).collect();
    ensure!(
        stored.leaves.len() == checked.len(),
        "the plan and the aggregator's input in `{}` disagree on the number of leaves",
        dir.display()
    );
    let aggregated = aggregate(&stored, &checked).map_err(|f| {
        anyhow::anyhow!(
            "the split stored in `{}` does not hold together: {}",
            dir.display(),
            f.public
        )
    })?;
    ensure!(
        aggregated == statement,
        "the split stored in `{}` is for another statement than the one stored with it",
        dir.display()
    );
    Ok(Checked {
        leaves,
        request: stored,
        statement,
        notes: Vec::new(),
        // Stored per leaf as "given_its_whole_reach": true for every leaf when the reduction
        // was off, and otherwise only for a leaf refused when reduced.
        by_lookups: plan["leaves"].as_array().is_none_or(|leaves| {
            leaves.iter().all(|l| {
                l["given_its_whole_reach"].as_bool() == l["refused_when_reduced"].as_bool()
            })
        }),
    })
}

#[cfg(test)]
mod tests;
