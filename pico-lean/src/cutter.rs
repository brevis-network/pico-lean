//! Cutting the checked order of the private units into leaves.
//!
//! A large proof is proved as several runs: each leaf checks a consecutive segment of the private
//! units and takes the earlier private units it refers to as assumed, by their interface. This
//! module decides where the cuts go. It is a set of pure functions over a [`Table`] of unit costs
//! and dependencies, which `profile.rs` fills from one profile run of the unsplit check.
//!
//! Nothing here is trusted: a wrong estimate or a wrong cut makes a leaf fail its precheck or
//! its proof. It cannot make a false statement verify.

use std::ops::Range;

use crate::rows;

/// How far below Pico's row limit a leaf is filled, in percent: a unit joins a leaf while the
/// high end of the leaf's estimated global rows stays at or under 95% of the limit. The high end
/// is itself the highest density of rows per predicted cycle seen over measured runs, so the
/// margin is on top of that. A leaf's exact count is known only once its guest has run in the
/// emulator; a leaf that is over all the same has to be cut again.
pub const ROW_MARGIN_PERCENT: u64 = 5;
/// The default budget of guest heap per leaf, as a share of the leaf guest's heap: the allocator
/// model is an estimate.
pub const DEFAULT_LEAF_HEAP_PERCENT: u64 = 85;
/// Guest cycles estimated from the binary export size, allocator bytes/requests, and host-recorded
/// `TypeChecker::eval` steps after loading. Fitted jointly across the 13 single-run calibration
/// fixtures and 25 Mathlib split leaves (`elliptic-logarithm-search`).
pub const CYCLES_PER_CHECK_BYTE: f64 = 27.0;
pub const CYCLES_PER_CHECK_REQUEST: f64 = 0.0;
pub const CYCLES_PER_EVAL_STEP: f64 = 620.0;
pub const CYCLES_PER_EXPORT_BYTE: f64 = 580.0;
/// Pre-`eval_steps` byte/export coefficients retained for runs where host `TypeChecker::eval`
/// steps are not recorded (`--checker both`, or an older 8-column `profile.txt`).
pub const LEGACY_CYCLES_PER_CHECK_BYTE: f64 = 40.0;
pub const LEGACY_CYCLES_PER_EXPORT_BYTE: f64 = 640.0;
/// Guest heap a check takes for every byte it holds live at its peak: block sizes are rounded
/// up and freed blocks of other sizes are not reused.
pub const CHECK_HEAP_FACTOR: f64 = 1.10;
/// Guest heap in use once a leaf has loaded its export, per byte of it and per declaration.
/// Fitted on 58 measured leaves of one large proof.
pub const LOAD_HEAP_PER_EXPORT_BYTE: f64 = 15.0;
pub const LOAD_HEAP_PER_DECLARATION: f64 = 8_500.0;
/// Rounded range of actual cycles relative to the estimate, over the current calibration runs.
/// Earlier runs on very large numerals fell farther below their estimates.
pub const PREDICTION_SPREAD_PERCENT: (i64, i64) = (-55, 35);
/// The aggregator's run, measured on the aggregator guest: a fixed part, per leaf (one claim,
/// which the SDK folds into the chain digest in software), and per entry of the lists it walks
/// (at keys of about 35 bytes; longer keys cost up to twice that).
pub const AGG_CYCLES_BASE: u64 = 9_000;
pub const AGG_CYCLES_PER_LEAF: u64 = 99_500;
pub const AGG_CYCLES_PER_ENTRY: u64 = 1_400;
/// Proving the aggregator's tree takes about this long per leaf on a CPU host (one deferred
/// node and one more combine node per leaf; measured with 64 threads), beside its own run.
pub const AGG_PROVE_MS_PER_LEAF: u64 = 10_000;

/// One unit of the pruned unsplit export: a declaration, or an inductive block.
#[derive(Clone, Debug, Default)]
pub struct Unit {
    /// The name of its first declaration. Private: for the private log and for refusals only.
    pub name: String,
    /// How many declarations it holds.
    pub declarations: u32,
    /// Estimated bytes of its own records in a binary export, the references in them apart:
    /// each of `iface_roots` and `proof_roots` is one reference more.
    pub record_bytes: u32,
    /// The term nodes a leaf loads with the unit's interface (its type; the value of a
    /// definition or an opaque; all of an inductive block), and the further ones it loads only
    /// when it establishes the unit (a theorem's proof).
    pub iface_roots: Vec<u32>,
    pub proof_roots: Vec<u32>,
    /// The units its interface refers to, and the further ones only its proof refers to, as
    /// indices into [`Table::units`].
    pub iface_deps: Vec<u32>,
    pub proof_deps: Vec<u32>,
    /// Measured by the profile run, for private units: bytes requested while the unit was
    /// checked and in how many requests, the most bytes its check held live on top of what was
    /// live before it, and its deepest native stack.
    pub check_bytes: u64,
    pub check_requests: u64,
    pub check_steps: u64,
    pub check_live: u64,
    pub stack: u64,
    /// The units its checks looked up in the environment in the profile run, the unit itself
    /// apart.
    pub lookups: Vec<u32>,
}

/// The names, levels and expressions of the export as one graph: every node has an estimated
/// size in a binary export, its references apart, and refers to other nodes. A node is loaded
/// once per leaf however many declarations share it.
///
/// A reference is written as the index of a record in its table, in as many bytes as the
/// index needs, and a leaf's tables are numbered afresh: the same reference is shorter in a
/// leaf than in the whole export. So a node's size is kept without its references, and a
/// leaf's references are priced at the width its own tables give them ([`Load::estimate`]).
#[derive(Clone, Debug, Default)]
pub struct Terms {
    size: Vec<u32>,
    first: Vec<u32>,
    refs: Vec<u32>,
    /// The nodes are the names, then the levels from this id on, then the expressions.
    levels_from: u32,
    exprs_from: u32,
}

/// The three tables of an export, as indices: names, levels, expressions.
pub const TABLES: usize = 3;
/// References are counted by the size of the index they hold in the whole export: bucket `b`
/// holds the indices from `2^b` to `2^(b+1) - 1`, and bucket 0 also index 0.
const BUCKETS: usize = 32;

impl Terms {
    /// Add a node and return its id. Nodes may refer to nodes added later.
    pub fn push(&mut self, size: u32, refs: &[u32]) -> u32 {
        let id = self.size.len() as u32;
        self.size.push(size);
        self.first.push(self.refs.len() as u32);
        self.refs.extend_from_slice(refs);
        id
    }

    /// Say where the levels and the expressions start. Without it every node is an expression.
    pub fn tables(&mut self, levels_from: u32, exprs_from: u32) {
        (self.levels_from, self.exprs_from) = (levels_from, exprs_from);
    }

    pub fn len(&self) -> usize {
        self.size.len()
    }

    /// The table a node is in, and its index there.
    fn place(&self, node: u32) -> (usize, u32) {
        if node >= self.exprs_from {
            (2, node - self.exprs_from)
        } else if node >= self.levels_from {
            (1, node - self.levels_from)
        } else {
            (0, node)
        }
    }

    /// How many records each table of the whole export has.
    fn records(&self) -> [u64; TABLES] {
        let (levels, exprs, end) = (self.levels_from, self.exprs_from, self.size.len() as u32);
        [levels, exprs - levels, end - exprs].map(u64::from)
    }

    fn refs(&self, node: u32) -> &[u32] {
        let i = node as usize;
        let end = self
            .first
            .get(i + 1)
            .map_or(self.refs.len(), |&e| e as usize);
        &self.refs[self.first[i] as usize..end]
    }
}

/// The mean number of bytes of a number spread evenly from `low` up to `high`, written as
/// LEB128: one byte below 128, two below 16,384, and so on.
fn mean_leb_bytes(low: f64, high: f64) -> f64 {
    if high - low < 1.0 {
        // One number.
        let mut bytes = 1.0;
        let mut bound = 128.0;
        while low >= bound {
            bytes += 1.0;
            bound *= 128.0;
        }
        return bytes;
    }
    let (mut total, mut bytes, mut from, mut bound) = (0.0, 1.0, 0.0f64, 128.0f64);
    loop {
        let (start, end) = (low.max(from), high.min(bound));
        if end > start {
            total += (end - start) * bytes;
        }
        if high <= bound {
            return total / (high - low);
        }
        (from, bound, bytes) = (bound, bound * 128.0, bytes + 1.0);
    }
}

/// What the cutter knows of one proof.
#[derive(Clone, Debug, Default)]
pub struct Table {
    /// Every unit of the export, public and private, in export order.
    pub units: Vec<Unit>,
    /// The private units in checked order, as indices into `units`.
    pub private: Vec<u32>,
    /// Units every leaf loads whatever it checks: those that hold one of the kernel's special
    /// names. The checker takes these names from the export's table of names, without a
    /// lookup, so a leaf has to hold what the unsplit export holds of them.
    pub always: Vec<u32>,
    pub terms: Terms,
    /// Estimated bytes every export begins with, whatever it holds.
    pub header_bytes: u32,
    /// Bytes of a binary export per estimated byte: the whole export's real size over the sum
    /// of its records' estimated sizes.
    pub byte_scale: f64,
    /// How a leaf is filled. Off: with the interface of every unit its own units reach,
    /// transitively. On: with the interface of the units its checks look up
    /// ([`Unit::lookups`]) and of the units of `always`, and no others; a declaration nothing
    /// looks up costs its leaf loading, hashing and a Merkle proof for nothing.
    pub by_lookups: bool,
    /// The unit that holds the target, and the units the target's statement reaches. The leaf
    /// that establishes the target is given them whatever its checks look up: the statement
    /// digest is computed from them.
    pub target: Option<(u32, Vec<u32>)>,
}

/// How a run's cost follows from what it loads and checks.
#[derive(Clone, Copy, Debug)]
pub struct CostModel {
    pub cycles_per_check_byte: f64,
    pub cycles_per_check_request: f64,
    pub cycles_per_eval_step: f64,
    pub cycles_per_export_byte: f64,
    pub load_heap_per_export_byte: f64,
    pub load_heap_per_declaration: f64,
    pub check_heap_factor: f64,
    pub rows: rows::Model,
}

impl Default for CostModel {
    fn default() -> Self {
        CostModel {
            cycles_per_check_byte: CYCLES_PER_CHECK_BYTE,
            cycles_per_check_request: CYCLES_PER_CHECK_REQUEST,
            cycles_per_eval_step: CYCLES_PER_EVAL_STEP,
            cycles_per_export_byte: CYCLES_PER_EXPORT_BYTE,
            load_heap_per_export_byte: LOAD_HEAP_PER_EXPORT_BYTE,
            load_heap_per_declaration: LOAD_HEAP_PER_DECLARATION,
            check_heap_factor: CHECK_HEAP_FACTOR,
            rows: rows::NANODA_SPLIT_LEAF,
        }
    }
}

impl CostModel {
    /// Cycle model for runs that do not record host `TypeChecker::eval` steps (`--checker both`,
    /// or an older 8-column `profile.txt`), preserving the pre-`eval_steps` byte/export fit.
    pub const fn without_eval_steps() -> Self {
        CostModel {
            cycles_per_check_byte: LEGACY_CYCLES_PER_CHECK_BYTE,
            cycles_per_check_request: CYCLES_PER_CHECK_REQUEST,
            cycles_per_eval_step: 0.0,
            cycles_per_export_byte: LEGACY_CYCLES_PER_EXPORT_BYTE,
            load_heap_per_export_byte: LOAD_HEAP_PER_EXPORT_BYTE,
            load_heap_per_declaration: LOAD_HEAP_PER_DECLARATION,
            check_heap_factor: CHECK_HEAP_FACTOR,
            rows: rows::NANODA_GUEST,
        }
    }

    /// Predicted guest cycles before the first check of a run that loads a binary export of
    /// `export_bytes`.
    pub fn loading(&self, export_bytes: u64) -> u64 {
        (export_bytes as f64 * self.cycles_per_export_byte) as u64
    }

    /// Predicted guest cycles of checks that request `bytes` of the allocator in `requests`
    /// requests (with `0` recorded `eval_steps`).
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn checking(&self, bytes: u64, requests: u64) -> u64 {
        self.checking_with_steps(bytes, requests, 0)
    }

    /// Predicted guest cycles of checks from allocator `(bytes, requests)` and host-recorded
    /// `TypeChecker::eval` steps (`eval_steps`).
    pub fn checking_with_steps(&self, bytes: u64, requests: u64, eval_steps: u64) -> u64 {
        (bytes as f64 * self.cycles_per_check_byte
            + requests as f64 * self.cycles_per_check_request
            + eval_steps as f64 * self.cycles_per_eval_step) as u64
    }

    /// Predicted guest cycles of a whole run: loading, then the checks.
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn cycles(&self, export_bytes: u64, check_bytes: u64, check_requests: u64) -> u64 {
        self.cycles_with_steps(export_bytes, check_bytes, check_requests, 0)
    }

    /// Predicted guest cycles of a whole run including host-recorded `eval_steps`.
    pub fn cycles_with_steps(
        &self,
        export_bytes: u64,
        check_bytes: u64,
        check_requests: u64,
        eval_steps: u64,
    ) -> u64 {
        self.loading(export_bytes)
            + self.checking_with_steps(check_bytes, check_requests, eval_steps)
    }
}

/// What a leaf may cost.
#[derive(Clone, Copy, Debug)]
pub struct Budgets {
    /// Predicted cycles of a leaf, for a user who wants smaller leaves than the row limit
    /// allows; `u64::MAX` for none. A unit that is over it alone still gets a leaf of its own.
    pub cycles: u64,
    /// Estimated guest heap of a leaf, in bytes. The same holds for a unit alone.
    pub heap: u64,
    /// The leaf guest's whole heap. No leaf is filled past it. A unit estimated over it alone
    /// gets a leaf all the same: the estimate has run a fifth too high, and the leaf's check
    /// under the allocator model is what tells whether the unit fits.
    pub heap_alone: u64,
    /// Pico's limit on the global row count of one run. Nothing is refused on an estimate of
    /// it: whether one unit alone fits is what its run in the emulator tells.
    pub row_limit: u64,
    /// A leaf is filled while the high end of its estimate is within the limit less this share
    /// of it, in percent.
    pub row_margin_percent: u64,
    /// log2 of the instructions per chunk the leaves will be proved with.
    pub chunk_log2: u8,
}

impl Budgets {
    /// The global rows a leaf is filled to: the limit less the margin.
    pub fn row_fill(&self) -> u64 {
        less_margin(self.row_limit, self.row_margin_percent)
    }
}

/// `row_limit` less a margin of `percent` of it: what the high end of an estimate is held to
/// where the estimate alone decides, for a leaf that is filled and for a run that is not counted.
pub fn less_margin(row_limit: u64, percent: u64) -> u64 {
    row_limit - row_limit / 100 * percent.min(100)
}

/// The estimated cost of one leaf.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct LeafEstimate {
    /// Bytes of the leaf's binary export: its own units whole, and the interface of every
    /// public and assumed unit it is given.
    pub export_bytes: u64,
    /// Declarations the leaf establishes, assumes, and loads from the public environment.
    pub established: u64,
    pub assumed: u64,
    pub public: u64,
    /// Predicted cycles of the whole run, and those of them spent before the first check:
    /// reading, decoding and hashing the export, and checking the witness.
    pub cycles: u64,
    pub loading: u64,
    pub heap: u64,
    pub rows: rows::Estimate,
    /// The deepest native stack of its checks.
    pub stack: u64,
}

/// A consecutive segment of the private units, as positions in [`Table::private`].
#[derive(Clone, Debug, PartialEq)]
pub struct Leaf {
    pub units: Range<usize>,
    pub estimate: LeafEstimate,
}

/// Why no cut exists.
#[derive(Clone, Debug, PartialEq)]
pub enum Refusal {
    /// The export has no private unit.
    NothingToCut,
}

impl Refusal {
    /// The refusal for the terminal.
    pub fn public_message(&self) -> String {
        match self {
            Refusal::NothingToCut => "the export has no private declaration to check".to_string(),
        }
    }
}

/// What one candidate leaf has loaded so far.
#[derive(Clone, Copy, Default)]
struct Load {
    /// Bytes outside references.
    fixed: u64,
    /// References per table, by the size of the index they hold in the whole export.
    refs: [[u64; BUCKETS]; TABLES],
    /// Records per table.
    records: [u64; TABLES],
    established: u64,
    assumed: u64,
    public: u64,
    check_bytes: u64,
    check_requests: u64,
    check_steps: u64,
    check_live: u64,
    stack: u64,
}

impl Load {
    /// One reference more, to `node`.
    fn reference(&mut self, terms: &Terms, node: u32) {
        let (table, index) = terms.place(node);
        self.refs[table][(index | 1).ilog2() as usize] += 1;
    }

    /// The estimated size of the leaf's export, before the table's scale. A leaf keeps some of
    /// the whole export's records, in their order, and numbers them afresh: a record that had
    /// index `i` among the `n` of its table has about index `i * kept / n` in the leaf, and a
    /// reference to it is as many bytes as that index needs.
    fn export_bytes(&self, terms: &Terms) -> f64 {
        let whole = terms.records();
        let mut bytes = self.fixed as f64;
        for table in 0..TABLES {
            let kept = if whole[table] == 0 {
                1.0
            } else {
                (self.records[table] as f64 / whole[table] as f64).min(1.0)
            };
            for (bucket, &count) in self.refs[table].iter().enumerate() {
                if count > 0 {
                    let low = if bucket == 0 {
                        0.0
                    } else {
                        (1u64 << bucket) as f64
                    };
                    let high = (1u64 << (bucket + 1)) as f64;
                    bytes += count as f64 * mean_leb_bytes(low * kept, high * kept);
                }
            }
        }
        bytes
    }

    fn estimate(&self, t: &Table, m: &CostModel, b: &Budgets) -> LeafEstimate {
        let export_bytes = (self.export_bytes(&t.terms) * t.byte_scale).ceil() as u64;
        let declarations = self.established + self.assumed + self.public;
        let loading = m.loading(export_bytes);
        let cycles = loading
            + m.checking_with_steps(self.check_bytes, self.check_requests, self.check_steps);
        let heap = (export_bytes as f64 * m.load_heap_per_export_byte
            + declarations as f64 * m.load_heap_per_declaration
            + self.check_live as f64 * m.check_heap_factor) as u64;
        LeafEstimate {
            export_bytes,
            established: self.established,
            assumed: self.assumed,
            public: self.public,
            cycles,
            loading,
            heap,
            rows: m.rows.estimate(cycles, heap, b.chunk_log2),
            stack: self.stack,
        }
    }
}

/// Walks candidate leaves over a table. A unit or a term node is counted once per leaf: each
/// carries the number of the leaf that loaded it last.
struct Walk<'t> {
    t: &'t Table,
    is_private: Vec<bool>,
    leaf: u32,
    unit_in: Vec<u32>,
    node_in: Vec<u32>,
    stack: Vec<u32>,
}

impl<'t> Walk<'t> {
    fn new(t: &'t Table) -> Self {
        let mut is_private = vec![false; t.units.len()];
        for &u in &t.private {
            is_private[u as usize] = true;
        }
        Walk {
            t,
            is_private,
            leaf: 0,
            unit_in: vec![0; t.units.len()],
            node_in: vec![0; t.terms.len()],
            stack: Vec::new(),
        }
    }

    /// Start a leaf: nothing is loaded but the export's header and the units every leaf loads.
    fn begin(&mut self, by_lookups: bool) -> Load {
        self.leaf += 1;
        let mut load = Load {
            fixed: u64::from(self.t.header_bytes),
            ..Load::default()
        };
        // By lookups a special unit comes alone, by its interface; else with all it reaches.
        for &u in &self.t.always {
            self.load(&mut load, u, !by_lookups);
        }
        load
    }

    /// Load the term nodes reachable from `roots` that this leaf had not loaded yet: their
    /// bytes, their references and one record each go to `load`.
    fn terms(&mut self, load: &mut Load, roots: &[u32]) {
        let terms = &self.t.terms;
        let mut stack = std::mem::take(&mut self.stack);
        stack.extend_from_slice(roots);
        while let Some(n) = stack.pop() {
            let i = n as usize;
            if self.node_in[i] == self.leaf {
                continue;
            }
            self.node_in[i] = self.leaf;
            load.fixed += u64::from(terms.size[i]);
            load.records[terms.place(n).0] += 1;
            let refs = terms.refs(n);
            for &r in refs {
                load.reference(terms, r);
            }
            stack.extend_from_slice(refs);
        }
        self.stack = stack;
    }

    /// A unit's own records: their bytes, and one reference per root. A theorem the leaf does
    /// not establish keeps a reference for its value, to its type.
    fn records(&self, load: &mut Load, unit: &Unit) {
        load.fixed += u64::from(unit.record_bytes);
        for &r in unit.iface_roots.iter().chain(&unit.proof_roots) {
            load.reference(&self.t.terms, r);
        }
    }

    /// Load a unit by its interface; with `reached`, also everything its interface reaches.
    fn load(&mut self, load: &mut Load, unit: u32, reached: bool) {
        let mut todo = vec![unit];
        while let Some(u) = todo.pop() {
            if self.unit_in[u as usize] == self.leaf {
                continue;
            }
            self.unit_in[u as usize] = self.leaf;
            let unit = &self.t.units[u as usize];
            self.records(load, unit);
            self.terms(load, &unit.iface_roots);
            if self.is_private[u as usize] {
                load.assumed += u64::from(unit.declarations);
            } else {
                load.public += u64::from(unit.declarations);
            }
            if reached {
                todo.extend_from_slice(&unit.iface_deps);
            }
        }
    }

    /// Add a unit the leaf establishes: the unit whole, and the interface of what it reaches or,
    /// `by_lookups`, of what its checks look up.
    fn establish(&mut self, load: &mut Load, unit: u32, by_lookups: bool) {
        let u = &self.t.units[unit as usize];
        if by_lookups {
            for &d in &u.lookups {
                self.load(load, d, false);
            }
            if let Some((_, statement)) = self.t.target.as_ref().filter(|(t, _)| *t == unit) {
                for &d in statement {
                    self.load(load, d, false);
                }
            }
        } else {
            for &d in u.iface_deps.iter().chain(&u.proof_deps) {
                self.load(load, d, true);
            }
        }
        self.unit_in[unit as usize] = self.leaf;
        self.records(load, u);
        self.terms(load, &u.iface_roots);
        self.terms(load, &u.proof_roots);
        load.established += u64::from(u.declarations);
        load.check_bytes += u.check_bytes;
        load.check_requests += u.check_requests;
        load.check_steps += u.check_steps;
        load.check_live = load.check_live.max(u.check_live);
        load.stack = load.stack.max(u.stack);
    }
}

/// Whether a leaf's estimate is within every budget: the high end of its global rows within
/// the limit less the margin, its heap, and the cycles the user asked for, if any.
pub fn within(e: &LeafEstimate, b: &Budgets) -> bool {
    e.rows.high <= b.row_fill() && e.heap <= b.heap.min(b.heap_alone) && e.cycles <= b.cycles
}

/// Cut the private units into consecutive leaves.
///
/// The rule: walk the units in checked order with a current leaf. A unit joins the leaf if the
/// leaf's estimate stays within the budgets: the high end of its global rows at or under the
/// row limit less the margin, its guest heap, and a number of cycles if the user set one. The
/// estimate counts what the leaf loads (its own units, and the interface of every public and
/// assumed unit it is given) as well as what it checks. Otherwise the leaf closes before the
/// unit. A cut falls only between units. A unit that is over a budget alone gets a leaf of its
/// own. Whether such a unit can be proved at all is not decided here, on an estimate: the
/// leaf's check under the allocator model tells whether it fits the guest's heap, and its run
/// in the emulator counts its rows.
///
/// Every unit is in exactly one leaf, a leaf of two or more units is within the budgets, and the
/// same table and budgets give the same cut.
pub fn cut(t: &Table, m: &CostModel, b: &Budgets) -> Result<Vec<Leaf>, Refusal> {
    if t.private.is_empty() {
        return Err(Refusal::NothingToCut);
    }
    let mut walk = Walk::new(t);
    let mut leaves = Vec::new();
    let mut start = 0;
    let mut load = walk.begin(t.by_lookups);
    let mut closed = None;
    for (p, &unit) in t.private.iter().enumerate() {
        walk.establish(&mut load, unit, t.by_lookups);
        let mut estimate = load.estimate(t, m, b);
        if p > start && !within(&estimate, b) {
            leaves.push(Leaf {
                units: start..p,
                estimate: closed.take().expect("the leaf held a unit"),
            });
            start = p;
            load = walk.begin(t.by_lookups);
            walk.establish(&mut load, unit, t.by_lookups);
            estimate = load.estimate(t, m, b);
        }
        closed = Some(estimate);
    }
    leaves.push(Leaf {
        units: start..t.private.len(),
        estimate: closed.expect("at least one unit"),
    });
    Ok(leaves)
}

/// The leaves of given cuts: `cuts` are the positions where a new leaf starts, ascending, none
/// at 0 or at the end. For a cut chosen elsewhere (a re-cut, a test).
pub fn leaves_at(t: &Table, m: &CostModel, b: &Budgets, cuts: &[usize]) -> Vec<Leaf> {
    let mut walk = Walk::new(t);
    let mut bounds = vec![0];
    bounds.extend_from_slice(cuts);
    bounds.push(t.private.len());
    bounds
        .windows(2)
        .map(|w| {
            let mut load = walk.begin(t.by_lookups);
            for &unit in &t.private[w[0]..w[1]] {
                walk.establish(&mut load, unit, t.by_lookups);
            }
            Leaf {
                units: w[0]..w[1],
                estimate: load.estimate(t, m, b),
            }
        })
        .collect()
}

/// The estimate of the leaf that establishes the private units at `units`.
pub fn estimate(t: &Table, m: &CostModel, b: &Budgets, units: Range<usize>) -> LeafEstimate {
    let mut walk = Walk::new(t);
    let mut load = walk.begin(t.by_lookups);
    for &unit in &t.private[units] {
        walk.establish(&mut load, unit, t.by_lookups);
    }
    load.estimate(t, m, b)
}

/// Where to cut a leaf in two: the position, strictly inside it, that puts about half of its
/// predicted check work on either side. `None` for a leaf of one unit.
pub fn halve(t: &Table, m: &CostModel, leaf: &Range<usize>) -> Option<usize> {
    if leaf.len() < 2 {
        return None;
    }
    let check_work = |p: usize| {
        let u = &t.units[t.private[p] as usize];
        m.checking_with_steps(u.check_bytes, u.check_requests, u.check_steps)
    };
    let total_check: u64 = leaf.clone().map(check_work).sum();
    if total_check > 0 {
        let mut before = 0;
        for p in leaf.start..leaf.end - 1 {
            before += check_work(p);
            if before * 2 >= total_check {
                return Some(p + 1);
            }
        }
        return Some(leaf.end - 1);
    }
    let load_work = |p: usize| u64::from(t.units[t.private[p] as usize].record_bytes).max(1);
    let total_load: u64 = leaf.clone().map(load_work).sum();
    let mut before = 0;
    for p in leaf.start..leaf.end - 1 {
        before += load_work(p);
        if before * 2 >= total_load {
            return Some(p + 1);
        }
    }
    Some(leaf.end - 1)
}

/// The estimated run of the aggregator over given leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AggEstimate {
    pub leaves: u64,
    /// Entries of all assumed and established lists.
    pub entries: u64,
    pub cycles: u64,
}

/// From the number of leaves and the total length of their lists.
pub fn aggregator_estimate(leaves: u64, entries: u64) -> AggEstimate {
    AggEstimate {
        leaves,
        entries,
        cycles: AGG_CYCLES_BASE + AGG_CYCLES_PER_LEAF * leaves + AGG_CYCLES_PER_ENTRY * entries,
    }
}

/// What a listing of leaves is made of, beside their figures.
#[derive(Clone, Copy, Debug)]
pub struct Listed<'a> {
    /// How many units each leaf holds, in the order of the leaves.
    pub units: &'a [usize],
    /// Whether the leaves' guests have run in the emulator. Their exact global rows are printed
    /// with those runs, so the listing gives no estimate of them and no leaf is over a budget
    /// for its rows.
    pub counted: bool,
}

/// The plan as the terminal shows it: one line per leaf with its estimated cycles, chunks, heap
/// and global rows, then the aggregator and the total. No name and no count of declarations:
/// both are private.
pub fn describe(
    title: &str,
    leaves: &[LeafEstimate],
    listed: Listed<'_>,
    agg: &AggEstimate,
    b: &Budgets,
) -> Vec<String> {
    use crate::prove::{cycles_per_chunk, millions};
    let cycles = if b.cycles == u64::MAX {
        String::new()
    } else {
        format!(", or {} cycles", millions(b.cycles))
    };
    let mut out = vec![format!(
        "{title}: {} leaf run(s) and one aggregator run; a leaf is filled until the high end of \
         its global rows reaches {}% of the limit, or {} MiB of heap{cycles}",
        leaves.len(),
        100 - b.row_margin_percent.min(100),
        b.heap >> 20
    )];
    for (i, e) in leaves.iter().enumerate() {
        // A leaf of one unit can be over a budget alone. One of several is over only by what
        // was measured of it after the plan was made.
        let alone = listed.units.get(i).is_none_or(|&units| units == 1);
        let fits = if listed.counted {
            e.heap <= b.heap.min(b.heap_alone) && e.cycles <= b.cycles
        } else {
            within(e, b)
        };
        let over = if fits {
            ""
        } else if !alone {
            " (over the plan's budget)"
        } else if e.rows.high > b.row_limit && !listed.counted {
            " (one declaration, over the budget alone: only its run in the emulator tells \
             whether its global rows fit one proof)"
        } else {
            " (one declaration, over the budget alone)"
        };
        let rows = if listed.counted {
            String::new()
        } else {
            format!(
                ", global rows estimated at {} of the limit",
                e.rows.of_limit(b.row_limit)
            )
        };
        out.push(format!(
            "  leaf {}: about {} cycles ({} of it loading), {} chunk(s), guest heap {} MiB\
             {rows}{over}",
            i + 1,
            millions(e.cycles),
            millions(e.loading),
            e.cycles.div_ceil(cycles_per_chunk(b.chunk_log2)).max(1),
            e.heap.div_ceil(1 << 20),
        ));
    }
    // The number of list entries is not printed: with one leaf it is the number of private
    // declarations. It is in the plan's file.
    out.push(format!(
        "  aggregator: about {} cycles; its proof takes about {} more per leaf on a CPU host",
        millions(agg.cycles),
        crate::prove::seconds(AGG_PROVE_MS_PER_LEAF),
    ));
    let total: u64 = leaves.iter().map(|e| e.cycles).sum::<u64>() + agg.cycles;
    let loading: u64 = leaves.iter().map(|e| e.loading).sum();
    out.push(format!(
        "  total: about {} cycles, {} of it the leaves loading their public and assumed \
         declarations",
        millions(total),
        millions(loading)
    ));
    out.push(format!(
        "  cycles are predicted from the native check: guest runs have taken from {}% fewer to \
         {}% more, and fewer still where the kernel computes with large numerals",
        -PREDICTION_SPREAD_PERCENT.0, PREDICTION_SPREAD_PERCENT.1
    ));
    out
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// A table for tests: `units[i] = (private, check_bytes, check_live, proof_bytes, deps)`.
    /// Every unit has one interface node of 100 bytes and a record of 10, its references to
    /// its nodes included (in tables this small a reference is one byte); a private unit also
    /// has a proof node of `proof_bytes`. `deps` are interface dependencies.
    pub(crate) fn table(units: &[(bool, u64, u64, u32, &[u32])]) -> Table {
        let mut t = Table {
            byte_scale: 1.0,
            ..Default::default()
        };
        for (i, &(private, check_bytes, check_live, proof_bytes, deps)) in units.iter().enumerate()
        {
            let iface = t.terms.push(100, &[]);
            let proof_roots = if private {
                vec![t.terms.push(proof_bytes, &[])]
            } else {
                vec![]
            };
            t.units.push(Unit {
                name: format!("u{i}"),
                declarations: 1,
                record_bytes: 9 - proof_roots.len() as u32,
                iface_roots: vec![iface],
                proof_roots,
                iface_deps: deps.to_vec(),
                proof_deps: vec![],
                check_bytes,
                check_requests: 0,
                check_steps: 0,
                check_live,
                stack: 0,
                lookups: vec![],
            });
            if private {
                t.private.push(i as u32);
            }
        }
        t
    }

    /// One cycle per byte a check requests and per export byte, none per request, heap = export
    /// bytes + live bytes, one unit of global rows per cycle: the arithmetic of a test can be
    /// done by hand.
    pub(crate) fn unit_model() -> CostModel {
        CostModel {
            cycles_per_check_byte: 1.0,
            cycles_per_check_request: 0.0,
            cycles_per_eval_step: 0.0,
            cycles_per_export_byte: 1.0,
            load_heap_per_export_byte: 1.0,
            load_heap_per_declaration: 0.0,
            check_heap_factor: 1.0,
            rows: rows::Model {
                per_million_cycles: (1e6, 1e6),
                per_million_cycles_small_chunks: (1e6, 1e6),
                fixed: 0,
            },
        }
    }

    pub(crate) fn budgets(cycles: u64, heap: u64) -> Budgets {
        Budgets {
            cycles,
            heap,
            heap_alone: u64::MAX,
            row_limit: u64::MAX,
            row_margin_percent: 0,
            chunk_log2: 23,
        }
    }

    /// A listing of a plan whose leaves hold one unit each.
    fn planned(leaves: &[LeafEstimate]) -> Listed<'static> {
        const ONE: [usize; 64] = [1; 64];
        Listed {
            units: &ONE[..leaves.len()],
            counted: false,
        }
    }

    fn ranges(leaves: &[Leaf]) -> Vec<Range<usize>> {
        leaves.iter().map(|l| l.units.clone()).collect()
    }

    #[test]
    fn a_leaf_closes_before_the_unit_that_takes_it_over_the_cycle_budget() {
        // Four private units, each: 110 bytes of interface and record, 90 of proof, 800 checked.
        let u: (bool, u64, u64, u32, &[u32]) = (true, 800, 0, 90, &[]);
        let t = table(&[u, u, u, u]);
        // A unit alone costs 1000 cycles. Two fit in 2000, three do not.
        let leaves = cut(&t, &unit_model(), &budgets(2000, u64::MAX)).unwrap();
        assert_eq!(ranges(&leaves), [0..2, 2..4]);
        assert_eq!(leaves[0].estimate.cycles, 2000);
        assert_eq!(leaves[0].estimate.export_bytes, 400);
        // One cycle less and every unit is alone.
        let leaves = cut(&t, &unit_model(), &budgets(1999, u64::MAX)).unwrap();
        assert_eq!(ranges(&leaves), [0..1, 1..2, 2..3, 3..4]);
        // A budget for all of them gives one leaf.
        let leaves = cut(&t, &unit_model(), &budgets(4000, u64::MAX)).unwrap();
        let whole = 0..4;
        assert_eq!(ranges(&leaves), [whole]);
    }

    #[test]
    fn a_leaf_pays_for_the_public_and_assumed_interfaces_it_loads() {
        // Unit 0 is public. Units 1 and 2 are private; 2 refers to 0 and to 1.
        let t = table(&[
            (false, 0, 0, 0, &[]),
            (true, 1000, 0, 90, &[]),
            (true, 1000, 0, 90, &[0, 1]),
        ]);
        let m = unit_model();
        let b = budgets(u64::MAX, u64::MAX);
        // Together: unit 1 whole (200), unit 2 whole (200), unit 0 by its interface (110).
        let one = leaves_at(&t, &m, &b, &[]);
        assert_eq!(one[0].estimate.export_bytes, 510);
        assert_eq!(
            (
                one[0].estimate.established,
                one[0].estimate.assumed,
                one[0].estimate.public
            ),
            (2, 0, 1)
        );
        // Cut between them: the second leaf loads unit 1 again, by its interface only.
        let two = leaves_at(&t, &m, &b, &[1]);
        assert_eq!(two[0].estimate.export_bytes, 200);
        assert_eq!(two[1].estimate.export_bytes, 200 + 110 + 110);
        assert_eq!(
            (
                two[1].estimate.established,
                two[1].estimate.assumed,
                two[1].estimate.public
            ),
            (1, 1, 1)
        );
        assert_eq!(two[1].estimate.cycles, 1000 + 420);
        // The cutter counts that load against the budget: both units in one leaf would cost
        // 510 + 2000. Unit 2 alone costs 1420, over the budget of 1400, and keeps a leaf of its
        // own all the same.
        let leaves = cut(&t, &m, &budgets(1400, u64::MAX)).unwrap();
        assert_eq!(ranges(&leaves), [0..1, 1..2]);
        assert_eq!(leaves[1].estimate, two[1].estimate);
    }

    #[test]
    fn interfaces_are_followed_through_assumed_units_and_shared_terms_count_once() {
        // 0 public; 1 private, refers to 0; 2 private, refers to 1 only.
        let mut t = table(&[
            (false, 0, 0, 0, &[]),
            (true, 0, 0, 50, &[0]),
            (true, 0, 0, 50, &[1]),
        ]);
        let m = unit_model();
        let b = budgets(u64::MAX, u64::MAX);
        // The leaf of unit 2 alone reaches unit 0 through the interface of unit 1.
        let two = leaves_at(&t, &m, &b, &[1]);
        assert_eq!(two[1].estimate.export_bytes, 160 + 110 + 110);
        assert_eq!(two[1].estimate.public, 1);
        // A term both interfaces share is loaded once per leaf.
        let shared = t.terms.push(1000, &[]);
        t.units[0].iface_roots.push(shared);
        t.units[1].iface_roots.push(shared);
        let two = leaves_at(&t, &m, &b, &[1]);
        // And each of the two records has one reference more, a byte.
        assert_eq!(two[1].estimate.export_bytes, 160 + 110 + 110 + 1000 + 2);
        // A unit every leaf loads is in a leaf that does not refer to it.
        t.always.push(0);
        t.units[1].iface_deps.clear();
        let two = leaves_at(&t, &m, &b, &[1]);
        assert_eq!(two[0].estimate.public, 1);
        assert_eq!(two[1].estimate.public, 1);
    }

    #[test]
    fn a_run_costs_its_export_and_what_its_checks_ask_of_the_allocator() {
        let m = CostModel::default();
        let per = |cycles: f64, units: u64| (cycles * units as f64) as u64;
        assert_eq!(m.loading(1_000), per(CYCLES_PER_EXPORT_BYTE, 1_000));
        assert_eq!(m.checking(1_000, 0), per(CYCLES_PER_CHECK_BYTE, 1_000));
        assert_eq!(m.checking(0, 1_000), per(CYCLES_PER_CHECK_REQUEST, 1_000));
        assert_eq!(
            m.checking_with_steps(0, 0, 1_000),
            per(CYCLES_PER_EVAL_STEP, 1_000)
        );
        assert_eq!(
            m.cycles_with_steps(1_000, 2_000, 3_000, 4_000),
            m.loading(1_000) + m.checking_with_steps(2_000, 3_000, 4_000)
        );
        // A leaf: what its export costs to load, and its units' checks by bytes and requests.
        let mut t = table(&[(true, 1000, 0, 90, &[]), (true, 3000, 0, 90, &[])]);
        t.units[0].check_requests = 7;
        t.units[1].check_requests = 5;
        let m = CostModel {
            cycles_per_check_request: 100.0,
            load_heap_per_declaration: 1000.0,
            ..unit_model()
        };
        let b = budgets(u64::MAX, u64::MAX);
        let one = &leaves_at(&t, &m, &b, &[])[0].estimate;
        assert_eq!(one.export_bytes, 400);
        assert_eq!(one.loading, 400);
        assert_eq!(one.cycles, 400 + 4000 + 12 * 100);
        assert_eq!(one.heap, 400 + 2 * 1000);
        let two = leaves_at(&t, &m, &b, &[1]);
        assert_eq!(two[0].estimate.cycles, 200 + 1000 + 700);
        assert_eq!(two[1].estimate.cycles, 200 + 3000 + 500);
    }

    /// Current default-guest runs in the emulator at 2^23: binary export bytes, allocator bytes
    /// and requests after loading, host-recorded `TypeChecker::eval` steps, and actual cycles.
    const MEASURED: [(u64, u64, u64, u64, u64); 13] = [
        (901, 12_975, 105, 405, 843_893),                // quick
        (66_034, 1_799_844, 1_184, 29_003, 81_637_227),  // sum-list-reverse
        (1_368, 705_008, 1_468, 36_636, 42_161_379),     // Eval
        (28_950, 5_552, 49, 353, 15_558_472),            // Str
        (3_163, 186_388, 1_652, 6_159, 5_036_762),       // Chain
        (1_241, 19_736, 224, 631, 990_914),              // Unfold
        (1_247, 19_736, 224, 631, 990_933),              // UnfoldDef
        (17_161, 10_101, 71, 292, 10_631_338),           // nat_gcd
        (2_009, 26_565, 268, 1_096, 1_863_069),          // proj_family
        (9_031, 9_450_067, 346, 87_215, 254_376_893),    // long_list
        (5_296, 14_691_743, 285, 103_168, 274_392_867),  // deep_term
        (4_279, 38_187, 278, 1_507, 3_575_743),          // private_structure
        (69_375, 2_029_660, 1_112, 52_197, 113_860_894), // wf_private
    ];
    /// Representative leaves from the 25-leaf Mathlib split benchmark (`elliptic-logarithm-search`),
    /// covering both reduction-heavy leaves and allocation-heavy leaves.
    const MATHLIB_LEAVES: [(u64, u64, u64, u64, u64); 6] = [
        (1_573_421, 134_421_120, 93_646, 3_902_845, 6_216_642_740), // leaf 1
        (1_734_597, 137_979_616, 106_371, 6_408_465, 11_151_797_940), // leaf 2 (heaviest)
        (1_001_068, 142_773_584, 48_452, 2_348_066, 5_235_044_476), // leaf 5
        (2_345_118, 127_248_696, 122_273, 6_040_121, 9_654_103_906), // leaf 14
        (2_154_599, 129_699_400, 80_351, 6_497_782, 10_749_161_775), // leaf 20
        (1_289_100, 23_984_688, 17_488, 832_166, 1_730_320_834),    // leaf 25 (tail)
    ];
    /// Historical runs of Lean's natural-number arithmetic on large literals.
    const LARGE_NUMERALS: [(u64, u64, u64, u64); 7] = [
        (12_217, 3_815_916, 3_114, 82_208_375),
        (10_903, 17_713_996, 4_248, 246_651_047),
        (10_264, 91_804_988, 10_679, 333_009_098),
        (10_550, 18_101_188, 702, 63_655_037),
        (8_868, 26_502_132, 785, 55_880_870),
        (10_717, 26_705_612, 822, 53_422_568),
        (9_910, 50_505_012, 1_025, 70_263_523),
    ];

    #[test]
    fn the_fitted_model_predicts_measured_guest_runs() {
        let m = CostModel::default();
        let over = |(export, bytes, requests, steps, cycles): (u64, u64, u64, u64, u64)| {
            (cycles as f64 / m.cycles_with_steps(export, bytes, requests, steps) as f64 - 1.0)
                * 100.0
        };
        for run in MEASURED.into_iter().chain(MATHLIB_LEAVES) {
            let percent = over(run);
            assert!(
                PREDICTION_SPREAD_PERCENT.0 as f64 <= percent
                    && percent <= PREDICTION_SPREAD_PERCENT.1 as f64,
                "{} cycles: {percent:.1}% over the prediction",
                run.4
            );
        }
        // Large numerals, the model's known gap: no more cycles than the others, and as little
        // as a small part of the prediction.
        let gap: Vec<f64> = LARGE_NUMERALS
            .iter()
            .map(|&(e, b, r, c)| over((e, b, r, 0, c)))
            .collect();
        assert!(
            gap.iter().all(|&p| p <= PREDICTION_SPREAD_PERCENT.1 as f64),
            "{gap:?}"
        );
        assert!(gap.iter().any(|&p| p < -75.0), "{gap:?}");
    }

    #[test]
    fn a_reference_is_priced_at_the_width_of_the_leafs_own_tables() {
        assert_eq!(mean_leb_bytes(0.0, 128.0), 1.0);
        assert_eq!(mean_leb_bytes(128.0, 256.0), 2.0);
        assert_eq!(mean_leb_bytes(0.0, 256.0), 1.5);
        assert_eq!(mean_leb_bytes(16_384.0, 32_768.0), 3.0);
        assert_eq!(
            mean_leb_bytes(8_192.0, 32_768.0),
            (8_192.0 * 2.0 + 16_384.0 * 3.0) / 24_576.0
        );
        // Narrower than one number: that number's width.
        assert_eq!(mean_leb_bytes(100.0, 100.5), 1.0);
        assert_eq!(mean_leb_bytes(200.0, 200.5), 2.0);

        // An export of 40,000 expressions. One unit's proof is a chain of 400 of them, at
        // indices from 30,000 on: each refers to the one before it, three bytes in the whole
        // export. The other 39,600 belong to a second unit's proof.
        let mut t = Table {
            byte_scale: 1.0,
            header_bytes: 7,
            ..Default::default()
        };
        let mut other = Vec::new();
        let mut chain: Vec<u32> = Vec::new();
        for i in 0..40_000u32 {
            if (30_000..30_400).contains(&i) {
                let before: Vec<u32> = chain.last().copied().into_iter().collect();
                chain.push(t.terms.push(5, &before));
            } else {
                other.push(t.terms.push(1, &[]));
            }
        }
        for roots in [vec![*chain.last().unwrap()], other] {
            t.units.push(Unit {
                name: "u".into(),
                declarations: 1,
                record_bytes: 10,
                proof_roots: roots,
                ..Unit::default()
            });
            t.private.push(t.units.len() as u32 - 1);
        }
        let (m, b) = (unit_model(), budgets(u64::MAX, u64::MAX));
        // The first unit alone: the header, its record, 400 expressions of 5 bytes, and 400
        // references (399 between the expressions and the record's own). The leaf keeps one
        // expression in a hundred, so an index near 30,000 becomes one near 300: two bytes.
        let alone = leaves_at(&t, &m, &b, &[1]);
        assert_eq!(alone[0].estimate.export_bytes, 7 + 10 + 400 * 5 + 400 * 2);
        // Both units in one leaf: every expression is kept, and the same references take the
        // three bytes they take in the whole export. The second unit's 39,600 references are
        // to indices of every size.
        let both = leaves_at(&t, &m, &b, &[]);
        let chain_part = 400 * 5 + 400 * 3;
        assert!(both[0].estimate.export_bytes > 7 + 10 + chain_part + 10 + 39_600 * 2);
        assert!(both[0].estimate.export_bytes < 7 + 10 + chain_part + 10 + 39_600 * 4);
    }

    #[test]
    fn a_leaf_is_filled_to_the_row_limit_less_the_margin() {
        // The unit model gives one unit of global rows per cycle. A unit alone costs 300.
        let u: (bool, u64, u64, u32, &[u32]) = (true, 100, 0, 90, &[]);
        let t = table(&[u, u, u, u, u, u, u]);
        let m = unit_model();
        let mut b = budgets(u64::MAX, u64::MAX);
        b.row_limit = 1000;
        // No margin: three units (900) fit under 1000, four do not.
        assert_eq!(ranges(&cut(&t, &m, &b).unwrap()), [0..3, 3..6, 6..7]);
        // A margin of 10% fills to 900: still three. Of 11%, to 890: two.
        b.row_margin_percent = 10;
        assert_eq!(b.row_fill(), 900);
        assert_eq!(ranges(&cut(&t, &m, &b).unwrap()), [0..3, 3..6, 6..7]);
        b.row_margin_percent = 11;
        assert_eq!(ranges(&cut(&t, &m, &b).unwrap()), [0..2, 2..4, 4..6, 6..7]);
        // The margin is for filling, not for refusing: a unit over the fill but not over the
        // limit gets a leaf of its own.
        b.row_margin_percent = 80;
        assert_eq!(b.row_fill(), 200);
        let leaves = cut(&t, &m, &b).unwrap();
        assert_eq!(leaves.len(), 7);
        assert!(!within(&leaves[0].estimate, &b));
        // A cycle budget, when the user sets one, binds as well.
        b.row_margin_percent = 0;
        b.cycles = 600;
        assert_eq!(ranges(&cut(&t, &m, &b).unwrap()), [0..2, 2..4, 4..6, 6..7]);
    }

    #[test]
    fn by_lookups_a_leaf_loads_what_its_checks_look_up_and_the_targets_statement() {
        // 0, 1, 2 public, each referring to the one before; 3 and 4 private. 4 refers to 2 and
        // to 3, so everything is in its reach.
        let mut t = table(&[
            (false, 0, 0, 0, &[]),
            (false, 0, 0, 0, &[0]),
            (false, 0, 0, 0, &[1]),
            (true, 100, 0, 90, &[]),
            (true, 100, 0, 90, &[2, 3]),
        ]);
        t.always.push(0);
        let m = unit_model();
        let b = budgets(u64::MAX, u64::MAX);
        let by_reach = leaves_at(&t, &m, &b, &[1]);
        assert_eq!(
            (by_reach[1].estimate.public, by_reach[1].estimate.assumed),
            (3, 1)
        );
        assert_eq!(by_reach[1].estimate.export_bytes, 200 + 4 * 110);
        // The check of unit 4 looked up unit 2 only: its leaf is given unit 2, and unit 0, the
        // special unit every leaf is given. It is given neither unit 1, which unit 2 reaches,
        // nor unit 3, which unit 4 names and never looks up.
        t.by_lookups = true;
        t.units[4].lookups = vec![2];
        let by_lookups = leaves_at(&t, &m, &b, &[1]);
        assert_eq!(
            (
                by_lookups[1].estimate.public,
                by_lookups[1].estimate.assumed
            ),
            (2, 0)
        );
        assert_eq!(by_lookups[1].estimate.export_bytes, 200 + 2 * 110);
        // The first leaf looked nothing up, and is given the special unit all the same. A
        // special unit comes alone: nothing of what it reaches comes with it.
        assert_eq!(by_lookups[0].estimate.export_bytes, 200 + 110);
        assert_eq!(by_lookups[0].estimate.public, 1);
        t.always = vec![1];
        let reaching = leaves_at(&t, &m, &b, &[1]);
        assert_eq!(reaching[0].estimate.public, 1);
        assert_eq!(reaching[0].estimate.export_bytes, 200 + 110);
        // Without a special unit, for what follows.
        t.always.clear();
        // A unit of the same leaf that is looked up is there already, whole.
        t.units[4].lookups = vec![2, 3];
        assert_eq!(leaves_at(&t, &m, &b, &[])[0].estimate.assumed, 0);
        assert_eq!(leaves_at(&t, &m, &b, &[1])[1].estimate.assumed, 1);
        // The leaf that establishes the target is given what the target's statement reaches.
        t.units[4].lookups = vec![2];
        t.target = Some((4, vec![0, 3]));
        let with_target = leaves_at(&t, &m, &b, &[1]);
        assert_eq!(
            (
                with_target[1].estimate.public,
                with_target[1].estimate.assumed
            ),
            (2, 1)
        );
        t.target = Some((3, vec![0]));
        let with_target = leaves_at(&t, &m, &b, &[1]);
        assert_eq!(with_target[0].estimate.public, 1);
        assert_eq!(with_target[1].estimate.public, 1);
        // The cutter plans with the same loads.
        assert_eq!(
            cut(&t, &m, &budgets(600, u64::MAX)).unwrap(),
            leaves_at(&t, &m, &budgets(600, u64::MAX), &[1])
        );
    }

    #[test]
    fn the_heap_of_a_leaf_is_its_export_and_its_largest_check() {
        let t = table(&[
            (true, 0, 5000, 90, &[]),
            (true, 0, 100, 90, &[]),
            (true, 0, 7000, 90, &[]),
        ]);
        let m = unit_model();
        let all = leaves_at(&t, &m, &budgets(u64::MAX, u64::MAX), &[]);
        assert_eq!(all[0].estimate.heap, 600 + 7000);
        // Under a heap budget of 5400 the first two fit together (400 + 5000); the third is
        // over it alone and keeps a leaf of its own.
        let leaves = cut(&t, &m, &budgets(u64::MAX, 5400)).unwrap();
        assert_eq!(ranges(&leaves), [0..2, 2..3]);
        assert_eq!(leaves[1].estimate.heap, 200 + 7000);
    }

    #[test]
    fn nothing_is_refused_on_an_estimate_of_heap_or_rows() {
        let t = table(&[(true, 500, 0, 90, &[]), (true, 500, 9000, 90, &[])]);
        let m = unit_model();
        // Heap: the second unit is estimated at 9200 bytes alone, over the whole heap. It gets
        // a leaf of its own, marked in the plan; its native check decides.
        let mut b = budgets(u64::MAX, u64::MAX);
        b.heap_alone = 9199;
        let leaves = cut(&t, &m, &b).unwrap();
        assert_eq!(ranges(&leaves), [0..1, 1..2]);
        assert_eq!(leaves[1].estimate.heap, 9200);
        assert!(within(&leaves[0].estimate, &b) && !within(&leaves[1].estimate, &b));
        let estimates: Vec<LeafEstimate> = leaves.iter().map(|l| l.estimate).collect();
        let lines = describe(
            "split plan",
            &estimates,
            planned(&estimates),
            &aggregator_estimate(2, 2),
            &b,
        );
        assert!(lines[2].contains("over the budget alone"), "{}", lines[2]);
        assert!(!lines[1].contains("over the budget alone"), "{}", lines[1]);
        // With one byte more of heap the unit is within it alone, and no longer marked.
        b.heap_alone = 9200;
        let leaves = cut(&t, &m, &b).unwrap();
        assert_eq!(ranges(&leaves), [0..1, 1..2]);
        assert!(within(&leaves[1].estimate, &b));

        // Rows: this model gives one unit of rows per cycle, and a unit alone costs 700 cycles.
        // An estimate over the row limit refuses nothing: the unit gets a leaf of its own, and
        // the plan says where the answer comes from.
        let mut b = budgets(u64::MAX, u64::MAX);
        b.row_limit = 699;
        let leaves = cut(&t, &m, &b).unwrap();
        assert_eq!(ranges(&leaves), [0..1, 1..2]);
        let estimates: Vec<LeafEstimate> = leaves.iter().map(|l| l.estimate).collect();
        let lines = describe(
            "split plan",
            &estimates,
            planned(&estimates),
            &aggregator_estimate(2, 2),
            &b,
        );
        assert!(
            lines[1].ends_with(
                "only its run in the emulator tells whether its global rows fit one proof)"
            ),
            "{}",
            lines[1]
        );
        // At the limit each unit fits alone, and two together do not.
        b.row_limit = 700;
        assert_eq!(ranges(&cut(&t, &m, &b).unwrap()), [0..1, 1..2]);
        assert_eq!(cut(&Table::default(), &m, &b), Err(Refusal::NothingToCut));
    }

    /// A small deterministic generator, so the property test needs no dependency.
    fn next(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *seed >> 33
    }

    #[test]
    fn every_unit_is_in_one_leaf_budgets_hold_and_the_cut_is_deterministic() {
        let mut seed = 7;
        for round in 0..200 {
            let n = 1 + next(&mut seed) as usize % 40;
            let mut spec = Vec::new();
            let mut deps: Vec<Vec<u32>> = Vec::new();
            for i in 0..n {
                let d: Vec<u32> = (0..i as u32)
                    .filter(|_| next(&mut seed).is_multiple_of(4))
                    .collect();
                deps.push(d);
                spec.push((
                    i == 0 || !next(&mut seed).is_multiple_of(3),
                    next(&mut seed) % 3000,
                    next(&mut seed) % 2000,
                    (next(&mut seed) % 500) as u32,
                ));
            }
            let units: Vec<(bool, u64, u64, u32, &[u32])> = spec
                .iter()
                .zip(&deps)
                .map(|(&(p, c, l, s), d)| (p, c, l, s, d.as_slice()))
                .collect();
            let t = table(&units);
            let m = unit_model();
            let mut b = budgets(1000 + next(&mut seed) % 8000, 1000 + next(&mut seed) % 6000);
            // Every other round the rows bind and not the cycles; the limit itself is out of
            // reach, so no unit is refused.
            if round % 2 == 1 {
                b.row_limit = 100 * b.cycles;
                b.row_margin_percent = 99;
                b.cycles = u64::MAX;
            }
            let leaves = cut(&t, &m, &b).unwrap();
            // Consecutive, non-empty, covering every private unit once.
            let mut at = 0;
            for l in &leaves {
                assert_eq!(l.units.start, at, "round {round}");
                assert!(l.units.end > l.units.start);
                at = l.units.end;
            }
            assert_eq!(at, t.private.len());
            // The estimates are those of the leaves as cut, and a leaf over a budget is one unit.
            let cuts: Vec<usize> = leaves[1..].iter().map(|l| l.units.start).collect();
            assert_eq!(leaves_at(&t, &m, &b, &cuts), leaves, "round {round}");
            for l in &leaves {
                assert!(
                    within(&l.estimate, &b) || l.units.len() == 1,
                    "round {round}"
                );
            }
            // Greedy: a leaf could not have taken the next unit as well.
            for pair in leaves.windows(2) {
                let both = estimate(&t, &m, &b, pair[0].units.start..pair[1].units.start + 1);
                assert!(!within(&both, &b), "round {round}");
            }
            assert_eq!(cut(&t, &m, &b).unwrap(), leaves);
        }
    }

    #[test]
    fn a_leaf_is_halved_where_its_check_work_is() {
        let u = |bytes| -> (bool, u64, u64, u32, &'static [u32]) { (true, bytes, 0, 0, &[]) };
        let t = table(&[u(10), u(10), u(60), u(10), u(10)]);
        let m = unit_model();
        assert_eq!(halve(&t, &m, &(0..5)), Some(3));
        assert_eq!(halve(&t, &m, &(0..2)), Some(1));
        assert_eq!(halve(&t, &m, &(3..5)), Some(4));
        // Both halves hold a unit even when the last unit has all the work.
        let t = table(&[u(0), u(0), u(100)]);
        assert_eq!(halve(&t, &m, &(0..3)), Some(2));
        assert_eq!(halve(&t, &m, &(2..3)), None);
        // Requests are work too: where they cost, the middle moves to them.
        let mut t = table(&[u(10), u(10), u(10), u(10)]);
        t.units[0].check_requests = 50;
        let by_requests = CostModel {
            cycles_per_check_request: 1.0,
            ..unit_model()
        };
        assert_eq!(halve(&t, &m, &(0..4)), Some(2));
        assert_eq!(halve(&t, &by_requests, &(0..4)), Some(1));
    }

    #[test]
    fn the_plan_names_no_declaration_and_marks_a_unit_over_the_budget() {
        let t = table(&[(true, 5000, 0, 90, &[]), (true, 100, 0, 90, &[])]);
        let m = unit_model();
        let b = budgets(1000, 1 << 30);
        let leaves = cut(&t, &m, &b).unwrap();
        let estimates: Vec<LeafEstimate> = leaves.iter().map(|l| l.estimate).collect();
        let agg = aggregator_estimate(2, 2);
        assert_eq!(
            agg.cycles,
            AGG_CYCLES_BASE + 2 * AGG_CYCLES_PER_LEAF + 2 * AGG_CYCLES_PER_ENTRY
        );
        let lines = describe("split plan", &estimates, planned(&estimates), &agg, &b);
        assert_eq!(lines.len(), 6);
        assert_eq!(
            lines[0],
            "split plan: 2 leaf run(s) and one aggregator run; a leaf is filled until the high \
             end of its global rows reaches 100% of the limit, or 1024 MiB of heap, or 0.0M \
             cycles"
        );
        let unbounded = Budgets {
            cycles: u64::MAX,
            row_margin_percent: 5,
            ..b
        };
        let title = &describe(
            "split plan",
            &estimates,
            planned(&estimates),
            &agg,
            &unbounded,
        )[0];
        assert!(
            title.ends_with("reaches 95% of the limit, or 1024 MiB of heap"),
            "{title}"
        );
        assert!(
            lines[1].ends_with("(one declaration, over the budget alone)"),
            "{}",
            lines[1]
        );
        // With a row limit the first leaf's high end is over, the line says so.
        let tight = Budgets {
            row_limit: estimates[0].rows.high - 1,
            ..b
        };
        let lines = describe("split plan", &estimates, planned(&estimates), &agg, &tight);
        assert!(lines[1].ends_with("fit one proof)"), "{}", lines[1]);
        assert!(
            lines[1].contains("global rows estimated at"),
            "{}",
            lines[1]
        );
        let lines = describe("split plan", &estimates, planned(&estimates), &agg, &b);
        assert!(!lines[2].contains("over the budget"), "{}", lines[2]);
        assert!(lines[1].contains("0.0M of it loading"), "{}", lines[1]);
        // The aggregator's line gives no count of list entries: with one leaf that is the
        // number of private declarations.
        assert!(
            lines[3].starts_with("  aggregator: about ") && !lines[3].contains("entries"),
            "{}",
            lines[3]
        );
        let cycles = crate::prove::millions(agg.cycles);
        assert!(
            lines[3].contains(&format!("about {cycles} cycles;")),
            "{}",
            lines[3]
        );
        assert!(
            lines[4].contains("of it the leaves loading"),
            "{}",
            lines[4]
        );
        let (fewer, more) = (-PREDICTION_SPREAD_PERCENT.0, PREDICTION_SPREAD_PERCENT.1);
        let spread = format!("from {fewer}% fewer to {more}% more");
        assert!(lines[5].contains(&spread), "{}", lines[5]);
        assert!(lines.iter().all(|l| !l.contains("u0") && !l.contains("u1")));

        // A leaf of several units that is over the budget is not "one declaration": it was
        // within the budget when it was planned, and measured over it.
        let listed = |units: &'static [usize], counted| Listed { units, counted };
        let lines = describe("split plan", &estimates, listed(&[3, 1], false), &agg, &b);
        assert!(
            lines[1].ends_with("of the limit (over the plan's budget)"),
            "{}",
            lines[1]
        );
        let lines = describe(
            "split plan",
            &estimates,
            listed(&[3, 1], false),
            &agg,
            &tight,
        );
        assert!(
            lines[1].ends_with("(over the plan's budget)"),
            "{}",
            lines[1]
        );
        // Once the guests have run in the emulator the listing estimates no rows, sends
        // nobody to the emulator, and counts no leaf over a budget for its rows.
        let lines = describe(
            "split plan",
            &estimates,
            listed(&[1, 1], true),
            &agg,
            &tight,
        );
        assert!(
            lines[1].ends_with("MiB (one declaration, over the budget alone)"),
            "{}",
            lines[1]
        );
        assert!(lines[2].ends_with("MiB"), "{}", lines[2]);
        assert!(lines
            .iter()
            .all(|l| !l.contains("rows") || l.contains("split plan")));
        let rows_only = Budgets {
            cycles: u64::MAX,
            ..tight
        };
        let lines = describe(
            "split plan",
            &estimates,
            listed(&[1, 1], true),
            &agg,
            &rows_only,
        );
        assert!(lines[1].ends_with("MiB"), "{}", lines[1]);
        let lines = describe(
            "split plan",
            &estimates,
            listed(&[1, 1], false),
            &agg,
            &rows_only,
        );
        assert!(lines[1].ends_with("fit one proof)"), "{}", lines[1]);
    }

    #[test]
    fn halve_bisects_zero_check_units_by_record_weight() {
        let u = |bytes| -> (bool, u64, u64, u32, &'static [u32]) { (true, bytes, 0, 0, &[]) };
        let t = table(&[u(0), u(0), u(0), u(0)]);
        let m = unit_model();
        assert_eq!(halve(&t, &m, &(0..4)), Some(2));

        let mut weighted = table(&[u(0), u(0), u(0), u(0)]);
        weighted.units[0].record_bytes = 300;
        weighted.units[1].record_bytes = 100;
        weighted.units[2].record_bytes = 100;
        weighted.units[3].record_bytes = 100;
        assert_eq!(halve(&weighted, &m, &(0..4)), Some(1));
    }
}
