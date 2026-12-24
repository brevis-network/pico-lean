//! Cutting a private development into segments ([`Planner`]), and what an interrupted `prove` needs
//! to go on with the same segments ([`save_plan`], [`load_plan`]).
//!
//! A segment is a range of private units, `[start, end)` in export order.

use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
    path::{Path, PathBuf},
    time::Duration,
};

use anyhow::{bail, ensure, Context, Result};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::{
    checker::Checker,
    layout,
    precheck::{self, Estimate, HeapLimits, Outcome},
    stmt::{
        pubenv::{ParsedForSlicing, PreparedSegment},
        Digest32,
    },
    verify::MAX_SEGMENTS,
};

pub type Range = (usize, usize);

/// Where the private units are cut: a cut at `c` starts a segment at unit `c`.
struct Cuts {
    units: usize,
    at: BTreeSet<usize>,
    /// Never a cut: a unit after it unfolds the proof of a theorem before it.
    barred: BTreeSet<usize>,
}

impl Cuts {
    fn none(units: usize) -> Self {
        Self {
            units,
            at: BTreeSet::new(),
            barred: BTreeSet::new(),
        }
    }

    fn ranges(&self) -> Vec<Range> {
        let starts = std::iter::once(0).chain(self.at.iter().copied());
        let ends = self.at.iter().copied().chain(std::iter::once(self.units));
        starts.zip(ends).collect()
    }

    /// `unit` needs the proof of the theorem at private unit `first`, so both go in one segment.
    fn keep_together(&mut self, first: usize, unit: usize) {
        for c in first + 1..=unit {
            self.barred.insert(c);
            self.at.remove(&c);
        }
    }

    /// Cut `range` into parts whose units cost up to `room` in all, or one uncuttable group more.
    /// False if nothing was cut.
    fn split(&mut self, range: Range, costs: &[u64], room: u64) -> bool {
        let (mut part, mut group) = (0u64, costs[range.0].max(1));
        let mut cut = false;
        // The first unit of the group being added up; a group ends where a cut is allowed.
        let mut group_start = range.0;
        for c in range.0 + 1..=range.1 {
            if c < range.1 && self.barred.contains(&c) {
                group += costs[c].max(1);
                continue;
            }
            if part > 0 && part + group > room {
                self.at.insert(group_start);
                cut = true;
                part = 0;
            }
            part += group;
            if c < range.1 {
                (group, group_start) = (costs[c].max(1), c);
            }
        }
        cut
    }
}

/// The segments of one proof, each of which passed its own native check.
pub struct Plan {
    pub chain_salt: Digest32,
    pub ranges: Vec<Range>,
    pub segments: Vec<PreparedSegment>,
    pub estimates: Vec<Estimate>,
}

/// Looks for a cut in which every segment passes the native check, fits the guest's heap and stays
/// within the chunk budget.
pub struct Planner<'a> {
    pub parsed: &'a ParsedForSlicing<'a>,
    /// The guest input of the uncut proof, which has passed the native check.
    pub whole: precheck::Input<'a>,
    /// Bytes that check requested for each private unit.
    pub unit_bytes: &'a [u64],
    /// The chunks to keep a segment within.
    pub budget: u64,
    /// The chunks of the uncut proof, if one guest has the heap for it.
    pub whole_chunks: Option<u64>,
    /// Chunks a check takes, from its estimate and the size of its export.
    pub chunks: &'a (dyn Fn(&Estimate, u64) -> u64 + Sync),
    /// The guest's heap; 0 for no limit.
    pub heap: u64,
    pub timeout: Duration,
    /// Where the segments' inputs and logs go, `NNNN/` each. Private.
    pub dir: &'a Path,
}

impl Planner<'_> {
    /// `None` when the proof is better left whole: no cut is allowed, or none makes it shorter. The
    /// first try puts units whose checks requested up to `room` bytes in each segment.
    pub fn plan(&self, room: u64, chain_salt: Digest32) -> Result<Option<Plan>> {
        let units = self.unit_bytes.len();
        let mut cuts = Cuts::none(units);
        // What a segment's check came to depends on its range alone: the salt stays the same.
        let mut passed: BTreeMap<Range, Estimate> = BTreeMap::new();
        let mut log = std::fs::File::create(self.dir.join("plan.log"))?;
        loop {
            // At the start, and again if every cut so far had to go.
            if cuts.at.is_empty() && !cuts.split((0, units), self.unit_bytes, room) {
                self.settle(&[])?;
                return Ok(None);
            }
            let ranges = cuts.ranges();
            ensure!(
                ranges.len() <= MAX_SEGMENTS,
                "this proof needs {} segments, more than the {MAX_SEGMENTS} a chain may have; raise \
                 --segment-chunks",
                ranges.len()
            );
            let segments =
                crate::stmt::pubenv::slice_parsed_export(self.parsed, &ranges, chain_salt)
                    .map_err(|e| slicing_error(e, self.dir))?;
            let outcomes = ranges
                .par_iter()
                .zip(&segments)
                .filter(|(range, _)| !passed.contains_key(*range))
                .map(|(&range, segment)| Ok((range, self.check(range, segment)?)))
                .collect::<Result<Vec<(Range, Outcome)>>>()?;

            let mut changed = false;
            for (range, outcome) in outcomes {
                match outcome {
                    Outcome::Passed(profile) => {
                        passed.insert(range, profile.estimate);
                    }
                    Outcome::OutOfHeap => {
                        writeln!(log, "units {range:?}: out of the guest's heap")?;
                        let half = self.bytes(range) / 2;
                        ensure!(
                            cuts.split(range, self.unit_bytes, half),
                            "the guest would run out of heap: a part of this proof that cannot be \
                             cut any further takes more than the guest's {:.2} GiB; details in {} \
                             (private). Nothing was proved; pass --ignore-heap-estimate to run the \
                             guest anyway",
                            self.heap as f64 / (1u64 << 30) as f64,
                            self.dir.join("plan.log").display()
                        );
                        changed = true;
                    }
                    Outcome::Rejected(status) => {
                        writeln!(log, "units {range:?}: refused ({status})")?;
                        let needs = self.unfolded(range)?;
                        ensure!(
                            !needs.is_empty(),
                            "the native check accepts this proof whole but refuses the segment of \
                             its private units {}..{} ({status}); details in {} (private). Nothing \
                             was proved. That should not happen: please report it. \
                             `--segment-chunks 0` proves it in one piece, if it fits",
                            range.0,
                            range.1,
                            self.unit_dir(range).join("precheck.log").display()
                        );
                        for (unit, first) in needs {
                            writeln!(
                                log,
                                "  `{}` (unit {unit}) unfolds the proof of `{}` (unit {first}): no \
                                 cut between them",
                                self.parsed.private_unit_name(unit),
                                self.parsed.private_unit_name(first)
                            )?;
                            cuts.keep_together(first, unit);
                        }
                        changed = true;
                    }
                }
            }
            // Sizes are looked at once the pieces are right: a refused one may still grow.
            let mut largest = 0;
            if !changed {
                for (range, segment) in ranges.iter().zip(&segments) {
                    let total = (self.chunks)(&passed[range], segment.export_bin.len() as u64);
                    largest = largest.max(total);
                    if total > self.budget {
                        writeln!(log, "units {range:?}: about {total} chunk(s)")?;
                        if let Some(room) = self.room(*range, total) {
                            changed |= cuts.split(*range, self.unit_bytes, room);
                        }
                    }
                }
            }
            if !changed {
                let whole = self.whole_chunks.unwrap_or(u64::MAX);
                if largest > self.budget && largest > whole - whole / 10 {
                    writeln!(
                        log,
                        "not cut: {largest} of {whole} chunk(s) stay in one segment"
                    )?;
                    self.settle(&[])?;
                    return Ok(None);
                }
                self.settle(&ranges)?;
                return Ok(Some(Plan {
                    chain_salt,
                    estimates: ranges.iter().map(|r| passed[r]).collect(),
                    ranges,
                    segments,
                }));
            }
        }
    }

    fn bytes(&self, range: Range) -> u64 {
        self.unit_bytes[range.0..range.1].iter().sum()
    }

    /// For a segment of `total` chunks, over the budget: the bytes of its units' checks to put in
    /// each part, or `None` if smaller parts are not worth it.
    ///
    /// What the units do not account for is the closure the segment needs, and each part reads most
    /// of that again. So a part gets what the budget leaves next to the closure, but at least half
    /// the budget: below that, the parts would mostly repeat each other. A closure of more than half
    /// the budget therefore leaves segments over it, by up to half as much again.
    fn room(&self, range: Range, total: u64) -> Option<u64> {
        let bytes = self.bytes(range);
        let check = Estimate {
            heap_peak: 0,
            bytes,
        };
        let own = (self.chunks)(&check, 0);
        let closure = total.saturating_sub(own);
        let room = self
            .budget
            .saturating_sub(closure)
            .max(self.budget / 2)
            .max(1);
        (own > room).then(|| (bytes as u128 * room as u128 / own as u128) as u64)
    }

    /// Where a segment's files are while the cut may still change.
    fn unit_dir(&self, range: Range) -> PathBuf {
        self.dir.join(format!("units-{}-{}", range.0, range.1))
    }

    fn check(&self, range: Range, segment: &PreparedSegment) -> Result<Outcome> {
        let dir = self.unit_dir(range);
        std::fs::create_dir_all(&dir)?;
        let paths = ["guest-export.bin", "request.bin", "witness.bin"].map(|name| dir.join(name));
        let [export, request, witness] = &paths;
        std::fs::write(export, &segment.export_bin)?;
        std::fs::write(request, &segment.request_bytes)?;
        std::fs::write(witness, &segment.witness_bytes)?;
        precheck::run_bytes(
            precheck::Input {
                export,
                request,
                witness,
            },
            &segment.expected_statement.encode(),
            HeapLimits {
                whole: self.heap,
                declaration: 0,
            },
            Checker::Nanoda,
            &dir.join("precheck.log"),
            self.timeout,
        )
        .with_context(|| format!("private units {}..{}", range.0, range.1))
    }

    /// Which units of a refused segment unfold the proof of an earlier private theorem.
    fn unfolded(&self, range: Range) -> Result<Vec<(usize, usize)>> {
        if range.0 == 0 {
            // Nothing comes before it.
            return Ok(Vec::new());
        }
        let log = self.unit_dir(range).join("unfolded.log");
        precheck::unfolded_theorems(self.whole, range, self.heap, &log, self.timeout)
    }

    /// The final segments' files under their numbers; those of cuts that were given up go.
    fn settle(&self, ranges: &[Range]) -> Result<()> {
        for (idx, range) in ranges.iter().enumerate() {
            std::fs::rename(self.unit_dir(*range), segment_dir(self.dir, idx))?;
        }
        for entry in std::fs::read_dir(self.dir)? {
            let entry = entry?;
            if entry.file_name().to_string_lossy().starts_with("units-") {
                std::fs::remove_dir_all(entry.path())?;
            }
        }
        Ok(())
    }
}

/// The details can name private declarations: they go to a log in `dir`, which is private.
fn slicing_error(e: crate::stmt::Error, dir: &Path) -> anyhow::Error {
    crate::prove::private_error(
        "cannot slice the private export into segments",
        e,
        &dir.join("slicing.log"),
    )
}

/// The export, ready to be cut.
pub fn parse<'a>(
    guest_export: &'a [u8],
    tree: &'a crate::stmt::PublicEnvTree,
    request: &'a crate::stmt::GuestRequest,
    dir: &Path,
) -> Result<ParsedForSlicing<'a>> {
    crate::stmt::pubenv::parse_for_slicing(guest_export, tree, request)
        .map_err(|e| slicing_error(e, dir))
}

/// `<dir>/NNNN`, as `prove` and `verify` number segments.
pub fn segment_dir(dir: &Path, idx: usize) -> PathBuf {
    dir.join(format!("{idx:04}"))
}

const PLAN_FILE: &str = "plan.json";
const PLAN_VERSION: u32 = 1;

#[derive(Serialize, Deserialize)]
struct SavedPlan {
    version: u32,
    /// [`inputs_digest`] of the run that made the plan.
    inputs: String,
    /// Private, like everything in this directory: it opens the chain's commitments to names.
    chain_salt: String,
    segments: Vec<SavedSegment>,
}

#[derive(Serialize, Deserialize)]
struct SavedSegment {
    start: usize,
    end: usize,
    heap_peak: u64,
    bytes: u64,
}

/// A digest of everything a segment proof depends on besides the plan. Two runs with the same
/// inputs can share the segments one of them has proved.
pub fn inputs_digest(parts: &[&[u8]]) -> String {
    let mut h = Sha256::new();
    h.update(b"pico-lean/segment-plan/v1\0");
    for p in parts {
        h.update((p.len() as u64).to_le_bytes());
        h.update(p);
    }
    hex::encode(h.finalize())
}

/// Record the plan next to its segments, for [`load_plan`] in a later run.
pub fn save_plan(dir: &Path, inputs: &str, plan: &Plan) -> Result<()> {
    let segments = plan
        .ranges
        .iter()
        .zip(&plan.estimates)
        .map(|(&(start, end), e)| SavedSegment {
            start,
            end,
            heap_peak: e.heap_peak,
            bytes: e.bytes,
        })
        .collect();
    let saved = SavedPlan {
        version: PLAN_VERSION,
        inputs: inputs.to_string(),
        chain_salt: hex::encode(plan.chain_salt),
        segments,
    };
    write_whole(&dir.join(PLAN_FILE), &serde_json::to_vec_pretty(&saved)?)
}

/// The plan a run with the same inputs left in `dir`, if it did not finish.
pub fn load_plan(dir: &Path, inputs: &str) -> Option<(Digest32, Vec<Range>, Vec<Estimate>)> {
    let saved: SavedPlan =
        serde_json::from_slice(&std::fs::read(dir.join(PLAN_FILE)).ok()?).ok()?;
    if saved.version != PLAN_VERSION || saved.inputs != inputs {
        return None;
    }
    let salt = hex::decode(&saved.chain_salt).ok()?.try_into().ok()?;
    let (ranges, estimates) = saved
        .segments
        .iter()
        .map(|s| {
            let estimate = Estimate {
                heap_peak: s.heap_peak,
                bytes: s.bytes,
            };
            ((s.start, s.end), estimate)
        })
        .unzip();
    Some((salt, ranges, estimates))
}

/// The proof is out: a later run makes a new one.
pub fn forget_plan(dir: &Path) -> Result<()> {
    std::fs::remove_file(dir.join(PLAN_FILE)).context("removing the finished plan")
}

/// How many segments of the plan in `dir` have a proof.
pub fn proved(dir: &Path, segments: usize) -> usize {
    (0..segments)
        .filter(|&i| segment_dir(dir, i).join(layout::PROOF).exists())
        .count()
}

/// Write a file that is either whole or absent, whenever the process ends.
pub fn write_whole(path: &Path, bytes: &[u8]) -> Result<()> {
    let tmp = path.with_extension("tmp");
    let write = || -> std::io::Result<()> {
        let mut f = std::fs::File::create(&tmp)?;
        f.write_all(bytes)?;
        f.sync_all()?;
        std::fs::rename(&tmp, path)
    };
    write().with_context(|| format!("cannot write `{}`", path.display()))
}

/// An empty directory for a new plan. What an earlier run with other inputs left there goes.
pub fn clear_dir(dir: &Path) -> Result<()> {
    match std::fs::remove_dir_all(dir) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => bail!("`{}`: {e}", dir.display()),
        _ => Ok(std::fs::create_dir_all(dir)?),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_split_keeps_parts_within_the_room() {
        let costs = [4, 4, 4, 4, 4, 4];
        let mut c = Cuts::none(6);
        assert_eq!(c.ranges(), [(0, 6)]);
        assert!(c.split((0, 6), &costs, 8));
        assert_eq!(c.ranges(), [(0, 2), (2, 4), (4, 6)]);
        // Only the range asked for is cut, and a unit over the room gets a part of its own.
        let costs = [1, 1, 9, 1, 1, 1];
        let mut c = Cuts::none(6);
        c.at.insert(1);
        assert!(c.split((1, 6), &costs, 3));
        assert_eq!(c.ranges(), [(0, 1), (1, 2), (2, 3), (3, 6)]);
        // One unit cannot be cut, nor can what already fits.
        assert!(!c.split((2, 3), &costs, 3));
        assert!(!c.split((3, 6), &costs, 3));
    }

    #[test]
    fn units_that_belong_together_are_never_cut_apart() {
        let costs = [1; 8];
        let mut c = Cuts::none(8);
        c.at.extend([2, 4]);
        // Unit 4 needs the proof of unit 1: the cuts at 2 and 4 go.
        c.keep_together(1, 4);
        assert_eq!(c.ranges(), [(0, 8)]);
        assert!(c.split((0, 8), &costs, 2));
        assert_eq!(c.ranges(), [(0, 1), (1, 5), (5, 7), (7, 8)]);
        // Everything tied together stays whole, however small the room.
        c.keep_together(0, 7);
        assert_eq!(c.ranges(), [(0, 8)]);
        assert!(!c.split((0, 8), &costs, 1));
    }

    #[test]
    fn a_plan_is_found_again_only_for_the_same_inputs() {
        let dir = tempfile::tempdir().unwrap();
        let plan = Plan {
            chain_salt: [7; 32],
            ranges: vec![(0, 3), (3, 4)],
            segments: Vec::new(),
            estimates: vec![
                Estimate {
                    heap_peak: 1,
                    bytes: 2,
                },
                Estimate {
                    heap_peak: 3,
                    bytes: 4,
                },
            ],
        };
        let inputs = inputs_digest(&[b"elf", b"export"]);
        assert!(load_plan(dir.path(), &inputs).is_none());
        save_plan(dir.path(), &inputs, &plan).unwrap();
        let (salt, ranges, estimates) = load_plan(dir.path(), &inputs).unwrap();
        assert_eq!((salt, ranges), (plan.chain_salt, plan.ranges.clone()));
        assert_eq!((estimates[1].heap_peak, estimates[1].bytes), (3, 4));
        // The lengths are part of the digest, so moving a byte between two inputs changes it.
        let other = inputs_digest(&[b"elfe", b"xport"]);
        assert_ne!(other, inputs);
        assert!(load_plan(dir.path(), &other).is_none());

        assert_eq!(proved(dir.path(), 2), 0);
        std::fs::create_dir(segment_dir(dir.path(), 1)).unwrap();
        write_whole(&segment_dir(dir.path(), 1).join(layout::PROOF), b"p").unwrap();
        assert_eq!(proved(dir.path(), 2), 1);

        // A cut-off file is no plan, and a finished run leaves none.
        std::fs::write(dir.path().join(PLAN_FILE), b"{\"version\":1,").unwrap();
        assert!(load_plan(dir.path(), &inputs).is_none());
        forget_plan(dir.path()).unwrap();
        clear_dir(dir.path()).unwrap();
        assert_eq!(proved(dir.path(), 2), 0);
    }
}
