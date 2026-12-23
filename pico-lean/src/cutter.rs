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

/// The default budget of predicted cycles per leaf. At the highest density of global rows seen
/// per predicted cycle, which allows for guest runs a quarter over the prediction, such a leaf
/// takes about 84% of Pico's row limit before the rows its heap adds.
pub const DEFAULT_LEAF_CYCLES: u64 = 6_000_000_000;
/// The default budget of guest heap per leaf, as a share of the leaf guest's heap: the allocator
/// model is an estimate.
pub const DEFAULT_LEAF_HEAP_PERCENT: u64 = 85;
/// Guest cycles per byte the native check requests from the allocator, and per byte of the
/// binary export the guest decodes (fitted on guest runs; see `prove.rs`).
pub const CYCLES_PER_ALLOC_BYTE: f64 = 10.3;
pub const CYCLES_PER_EXPORT_BYTE: f64 = 310.0;
/// Guest heap a check takes for every byte it holds live at its peak: block sizes are rounded
/// up and freed blocks of other sizes are not reused.
pub const CHECK_HEAP_FACTOR: f64 = 1.10;
/// Bytes a leaf requests from the allocator while it loads its export, before any check: per
/// byte of the export (reading and decoding it), per byte of what it also hashes (the guest
/// computes the digest of every declaration's interface; a proof is decoded and not hashed),
/// and per declaration (its witness entry). From the loading phases of a 58 MB export; a
/// profile run scales the three together to its own export (`CostModel::load_scale`).
pub const LOAD_ALLOC_PER_EXPORT_BYTE: f64 = 14.3;
pub const LOAD_ALLOC_PER_HASHED_BYTE: f64 = 57.0;
pub const LOAD_ALLOC_PER_DECLARATION: f64 = 3_700.0;
/// Guest heap in use once a leaf has loaded its export, per byte of it and per declaration.
/// Fitted on 58 measured leaves of the same input (13% under to 39% over).
pub const LOAD_HEAP_PER_EXPORT_BYTE: f64 = 15.0;
pub const LOAD_HEAP_PER_DECLARATION: f64 = 8_500.0;
/// How far the guest's true cycles have been from the predicted ones, in percent, over 58
/// leaves of a large input run in the emulator: from 1% fewer to 25% more.
pub const PREDICTION_SPREAD_PERCENT: (i64, i64) = (-1, 25);
/// The aggregator's run. Per leaf: one claim, measured at about 96,000 cycles on a test
/// aggregator of the pinned Pico (the SDK folds each claim into the chain digest in software).
/// Per entry of the lists it walks, and the fixed part: NOT MEASURED, placeholders until the
/// aggregator guest exists.
pub const AGG_CYCLES_BASE: u64 = 300_000;
pub const AGG_CYCLES_PER_LEAF: u64 = 96_000;
pub const AGG_CYCLES_PER_ENTRY: u64 = 4_000;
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
    /// Estimated bytes of its own records in a binary export.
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
    /// checked, the most bytes its check held live on top of what was live before it, and its
    /// deepest native stack.
    pub check_bytes: u64,
    pub check_live: u64,
    pub stack: u64,
    /// The units its checks looked up in the environment in the profile run, the unit itself
    /// apart.
    pub lookups: Vec<u32>,
}

/// The names, levels and expressions of the export as one graph: every node has an estimated
/// size in a binary export and refers to other nodes. A node is loaded once per leaf however
/// many declarations share it.
#[derive(Clone, Debug, Default)]
pub struct Terms {
    size: Vec<u32>,
    first: Vec<u32>,
    refs: Vec<u32>,
}

impl Terms {
    /// Add a node and return its id. Nodes may refer to nodes added later.
    pub fn push(&mut self, size: u32, refs: &[u32]) -> u32 {
        let id = self.size.len() as u32;
        self.size.push(size);
        self.first.push(self.refs.len() as u32);
        self.refs.extend_from_slice(refs);
        id
    }

    pub fn len(&self) -> usize {
        self.size.len()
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

/// What the cutter knows of one proof.
#[derive(Clone, Debug, Default)]
pub struct Table {
    /// Every unit of the export, public and private, in export order.
    pub units: Vec<Unit>,
    /// The private units in checked order, as indices into `units`.
    pub private: Vec<u32>,
    /// Units every leaf loads whatever it checks (the kernel's special names), when leaves
    /// load everything their units reach.
    pub always: Vec<u32>,
    pub terms: Terms,
    /// Bytes of a binary export per estimated byte of `record_bytes` and of the term sizes.
    pub byte_scale: f64,
    /// How a leaf is filled. Off: with the interface of every unit its own units reach,
    /// transitively. On: with the interface of the units its checks look up
    /// ([`Unit::lookups`]) and no others; a declaration nothing looks up costs its leaf loading,
    /// hashing and a Merkle proof for nothing.
    pub by_lookups: bool,
    /// The unit that holds the target, and the units the target's statement reaches. The leaf
    /// that establishes the target is given them whatever its checks look up: the statement
    /// digest is computed from them.
    pub target: Option<(u32, Vec<u32>)>,
}

/// How a leaf's cost follows from what it loads and checks.
#[derive(Clone, Copy, Debug)]
pub struct CostModel {
    pub cycles_per_alloc_byte: f64,
    pub cycles_per_export_byte: f64,
    pub load_alloc_per_export_byte: f64,
    pub load_alloc_per_hashed_byte: f64,
    pub load_alloc_per_declaration: f64,
    /// What a profile run found the three figures above to be off by, together, on its own
    /// export; 1 without a profile.
    pub load_scale: f64,
    pub load_heap_per_export_byte: f64,
    pub load_heap_per_declaration: f64,
    pub check_heap_factor: f64,
    pub rows: rows::Model,
}

impl Default for CostModel {
    fn default() -> Self {
        CostModel {
            cycles_per_alloc_byte: CYCLES_PER_ALLOC_BYTE,
            cycles_per_export_byte: CYCLES_PER_EXPORT_BYTE,
            load_alloc_per_export_byte: LOAD_ALLOC_PER_EXPORT_BYTE,
            load_alloc_per_hashed_byte: LOAD_ALLOC_PER_HASHED_BYTE,
            load_alloc_per_declaration: LOAD_ALLOC_PER_DECLARATION,
            load_scale: 1.0,
            load_heap_per_export_byte: LOAD_HEAP_PER_EXPORT_BYTE,
            load_heap_per_declaration: LOAD_HEAP_PER_DECLARATION,
            check_heap_factor: CHECK_HEAP_FACTOR,
            rows: rows::NANODA_GUEST,
        }
    }
}

impl CostModel {
    /// Predicted guest cycles of a run that requests `alloc_bytes` and decodes `export_bytes`.
    pub fn cycles(&self, alloc_bytes: u64, export_bytes: u64) -> u64 {
        (alloc_bytes as f64 * self.cycles_per_alloc_byte
            + export_bytes as f64 * self.cycles_per_export_byte) as u64
    }

    /// Bytes requested while loading an export of `export_bytes`, `hashed_bytes` of them in
    /// interfaces, with `declarations` declarations.
    pub fn load_alloc(&self, export_bytes: u64, hashed_bytes: u64, declarations: u64) -> u64 {
        (self.load_scale
            * (export_bytes as f64 * self.load_alloc_per_export_byte
                + hashed_bytes as f64 * self.load_alloc_per_hashed_byte
                + declarations as f64 * self.load_alloc_per_declaration)) as u64
    }
}

/// What a leaf may cost.
#[derive(Clone, Copy, Debug)]
pub struct Budgets {
    /// Predicted cycles of a leaf. A unit that is over it alone still gets a leaf of its own.
    pub cycles: u64,
    /// Estimated guest heap of a leaf, in bytes. The same holds for a unit alone.
    pub heap: u64,
    /// The leaf guest's whole heap: a unit estimated over it alone cannot be checked in any cut.
    pub heap_alone: u64,
    /// Pico's limit on the global row count of one run. A leaf is planned so that even the high
    /// end of its estimate is within it; a unit alone is refused when even the low end is over.
    pub row_limit: u64,
    /// log2 of the instructions per chunk the leaves will be proved with.
    pub chunk_log2: u8,
}

/// The estimated cost of one leaf.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct LeafEstimate {
    /// Bytes of the leaf's binary export: its own units whole, and the interface of every
    /// public and assumed unit they reach.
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

/// Which limit a unit exceeds alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    Heap,
    GlobalRows,
}

/// Why no cut exists.
#[derive(Clone, Debug, PartialEq)]
pub enum Refusal {
    /// The unit at `position` is over a limit in a leaf of its own, so no cut helps.
    UnitTooLarge {
        position: usize,
        /// Private.
        name: String,
        limit: Limit,
        /// The estimate and the limit, in bytes or in units of 1024 rows.
        needs: u64,
        allowed: u64,
        /// The predicted cycles of a leaf that holds this unit alone.
        cycles: u64,
    },
    /// The export has no private unit.
    NothingToCut,
}

impl Refusal {
    /// The refusal for the terminal: no private name in it.
    pub fn public_message(&self) -> String {
        match self {
            Refusal::UnitTooLarge {
                limit: Limit::Heap,
                needs,
                allowed,
                ..
            } => format!(
                "one private declaration alone would take about {} MiB of guest heap, more than \
                 the {} MiB a leaf has: no cut helps",
                needs.div_ceil(1 << 20),
                allowed >> 20
            ),
            Refusal::UnitTooLarge {
                limit: Limit::GlobalRows,
                needs,
                allowed,
                cycles,
                ..
            } => format!(
                "one private declaration alone takes about {} cycles to check, and at least \
                 {needs} units of global rows where one proof has {allowed}: no cut helps",
                crate::prove::millions(*cycles)
            ),
            Refusal::NothingToCut => "the export has no private declaration to check".to_string(),
        }
    }

    /// The private name the refusal is about, for the private log.
    pub fn private_name(&self) -> Option<&str> {
        match self {
            Refusal::UnitTooLarge { name, .. } => Some(name),
            Refusal::NothingToCut => None,
        }
    }
}

/// What one candidate leaf has loaded so far.
#[derive(Clone, Copy, Default)]
struct Load {
    raw_bytes: u64,
    /// The part of `raw_bytes` in interfaces: what the leaf hashes as well as decodes.
    raw_hashed: u64,
    established: u64,
    assumed: u64,
    public: u64,
    check_bytes: u64,
    check_live: u64,
    stack: u64,
}

impl Load {
    fn estimate(&self, t: &Table, m: &CostModel, b: &Budgets) -> LeafEstimate {
        let export_bytes = (self.raw_bytes as f64 * t.byte_scale).ceil() as u64;
        let hashed_bytes = (self.raw_hashed as f64 * t.byte_scale).ceil() as u64;
        let declarations = self.established + self.assumed + self.public;
        let loading = m.cycles(
            m.load_alloc(export_bytes, hashed_bytes, declarations),
            export_bytes,
        );
        let cycles = loading + m.cycles(self.check_bytes, 0);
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
    node_hashed: Vec<u32>,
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
            node_hashed: vec![0; t.terms.len()],
            stack: Vec::new(),
        }
    }

    /// Start a leaf: nothing is loaded but the units every leaf loads.
    fn begin(&mut self, by_lookups: bool) -> Load {
        self.leaf += 1;
        let mut load = Load::default();
        if !by_lookups {
            for &u in &self.t.always {
                self.load(&mut load, u, true);
            }
        }
        load
    }

    /// Load the term nodes reachable from `roots`: the estimated bytes of those this leaf had
    /// not loaded yet go to `load.raw_bytes`. With `hashed`, the nodes are part of an interface,
    /// and those not yet counted as hashed in this leaf go to `load.raw_hashed` as well (a node
    /// a proof loaded first is hashed once an interface reaches it).
    fn terms(&mut self, load: &mut Load, roots: &[u32], hashed: bool) {
        let mut stack = std::mem::take(&mut self.stack);
        stack.extend_from_slice(roots);
        while let Some(n) = stack.pop() {
            let i = n as usize;
            let seen = if hashed {
                &mut self.node_hashed
            } else {
                &mut self.node_in
            };
            if seen[i] == self.leaf {
                continue;
            }
            seen[i] = self.leaf;
            let size = u64::from(self.t.terms.size[i]);
            if hashed {
                load.raw_hashed += size;
                if self.node_in[i] != self.leaf {
                    self.node_in[i] = self.leaf;
                    load.raw_bytes += size;
                }
            } else {
                load.raw_bytes += size;
            }
            stack.extend_from_slice(self.t.terms.refs(n));
        }
        self.stack = stack;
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
            let record = u64::from(unit.record_bytes);
            load.raw_bytes += record;
            load.raw_hashed += record;
            self.terms(load, &unit.iface_roots, true);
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
        let record = u64::from(u.record_bytes);
        load.raw_bytes += record;
        load.raw_hashed += record;
        self.terms(load, &u.iface_roots, true);
        self.terms(load, &u.proof_roots, false);
        load.established += u64::from(u.declarations);
        load.check_bytes += u.check_bytes;
        load.check_live = load.check_live.max(u.check_live);
        load.stack = load.stack.max(u.stack);
    }
}

/// Whether a leaf's estimate is within every budget.
pub fn within(e: &LeafEstimate, b: &Budgets) -> bool {
    e.cycles <= b.cycles && e.heap <= b.heap.min(b.heap_alone) && e.rows.high <= b.row_limit
}

/// The limit a leaf of one unit is over, if any: only what no cut changes.
fn over_alone(e: &LeafEstimate, b: &Budgets) -> Option<(Limit, u64, u64)> {
    if e.heap > b.heap_alone {
        Some((Limit::Heap, e.heap, b.heap_alone))
    } else if e.rows.low > b.row_limit {
        Some((Limit::GlobalRows, e.rows.low, b.row_limit))
    } else {
        None
    }
}

/// Cut the private units into consecutive leaves.
///
/// The rule: walk the units in checked order with a current leaf. A unit joins the leaf if the
/// leaf's estimate stays within the budgets of cycles, heap and global rows; the estimate counts
/// what the leaf loads (its own units, and the interface of every public and assumed unit they
/// reach) as well as what it checks. Otherwise the leaf closes before the unit. A cut falls only
/// between units. A unit that is over a budget alone gets a leaf of its own, unless it is over
/// the whole heap or the row limit, which is a refusal.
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
        if p == start {
            if let Some((limit, needs, allowed)) = over_alone(&estimate, b) {
                return Err(Refusal::UnitTooLarge {
                    position: p,
                    name: t.units[unit as usize].name.clone(),
                    limit,
                    needs,
                    allowed,
                    cycles: estimate.cycles,
                });
            }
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

/// The export bytes, hashed bytes and declarations of the unsplit run: every unit loaded,
/// the private ones whole. What a profile's loading figure is fitted against.
pub fn whole_load(t: &Table) -> (u64, u64, u64) {
    let mut walk = Walk::new(t);
    let mut load = walk.begin(false);
    for &unit in &t.private {
        walk.establish(&mut load, unit, false);
    }
    // The unsplit export keeps every unit it has, reached from a private one or not.
    for unit in 0..t.units.len() as u32 {
        walk.load(&mut load, unit, true);
    }
    let scaled = |raw: u64| (raw as f64 * t.byte_scale).ceil() as u64;
    (
        scaled(load.raw_bytes),
        scaled(load.raw_hashed),
        load.established + load.assumed + load.public,
    )
}

/// Where to cut a leaf in two: the position, strictly inside it, that puts about half of its
/// check work on either side, or the nearest position to it that `allowed` admits. `None` when
/// no position inside the leaf is allowed (a leaf of one unit has none).
pub fn halve(t: &Table, leaf: &Range<usize>, allowed: impl Fn(usize) -> bool) -> Option<usize> {
    if leaf.len() < 2 {
        return None;
    }
    let bytes = |p: usize| t.units[t.private[p] as usize].check_bytes;
    let total: u64 = leaf.clone().map(bytes).sum();
    let mut before = 0;
    let mut middle = leaf.end - 1;
    for p in leaf.start..leaf.end - 1 {
        before += bytes(p);
        if before * 2 >= total {
            middle = p + 1;
            break;
        }
    }
    (leaf.start + 1..leaf.end)
        .filter(|&p| allowed(p))
        .min_by_key(|&p| p.abs_diff(middle))
}

/// The estimated run of the aggregator over given leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AggEstimate {
    pub leaves: u64,
    /// Entries of all assumed and established lists.
    pub entries: u64,
    pub cycles: u64,
}

/// From the number of leaves and the total length of their lists. The cycle figure rests on
/// placeholder constants (see [`AGG_CYCLES_PER_ENTRY`]).
pub fn aggregator_estimate(leaves: u64, entries: u64) -> AggEstimate {
    AggEstimate {
        leaves,
        entries,
        cycles: AGG_CYCLES_BASE + AGG_CYCLES_PER_LEAF * leaves + AGG_CYCLES_PER_ENTRY * entries,
    }
}

/// The plan as the terminal shows it: one line per leaf with its estimated cycles, chunks, heap
/// and global rows, then the aggregator and the total. No name and no count of declarations:
/// both are private.
pub fn describe(
    title: &str,
    leaves: &[LeafEstimate],
    agg: &AggEstimate,
    b: &Budgets,
) -> Vec<String> {
    use crate::prove::{cycles_per_chunk, millions};
    let mut out = vec![format!(
        "{title}: {} leaf run(s) and one aggregator run; budget per leaf {} cycles, {} MiB heap",
        leaves.len(),
        millions(b.cycles),
        b.heap >> 20
    )];
    for (i, e) in leaves.iter().enumerate() {
        let alone = if within(e, b) {
            ""
        } else if e.rows.high > b.row_limit {
            " (one declaration, over the budget alone: its global rows may not fit one proof)"
        } else {
            " (one declaration, over the budget alone)"
        };
        out.push(format!(
            "  leaf {}: about {} cycles ({} of it loading), {} chunk(s), guest heap {} MiB, \
             global rows {} of the limit{alone}",
            i + 1,
            millions(e.cycles),
            millions(e.loading),
            e.cycles.div_ceil(cycles_per_chunk(b.chunk_log2)).max(1),
            e.heap.div_ceil(1 << 20),
            e.rows.of_limit(b.row_limit),
        ));
    }
    out.push(format!(
        "  aggregator: about {} cycles for {} list entries (cycles per entry are not measured \
         yet); its proof takes about {} more per leaf on a CPU host",
        millions(agg.cycles),
        agg.entries,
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
         {}% more",
        -PREDICTION_SPREAD_PERCENT.0, PREDICTION_SPREAD_PERCENT.1
    ));
    out
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// A table for tests: `units[i] = (private, check_bytes, check_live, proof_bytes, deps)`.
    /// Every unit has one interface node of 100 bytes and a record of 10; a private unit also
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
                record_bytes: 10,
                iface_roots: vec![iface],
                proof_roots,
                iface_deps: deps.to_vec(),
                proof_deps: vec![],
                check_bytes,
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

    /// One cycle per requested byte and per export byte, no loading overhead, heap = export
    /// bytes + live bytes: the arithmetic of a test can be done by hand.
    pub(crate) fn unit_model() -> CostModel {
        CostModel {
            cycles_per_alloc_byte: 1.0,
            cycles_per_export_byte: 1.0,
            load_alloc_per_export_byte: 0.0,
            load_alloc_per_hashed_byte: 0.0,
            load_alloc_per_declaration: 0.0,
            load_scale: 1.0,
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
            chunk_log2: 23,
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
        assert_eq!(two[1].estimate.export_bytes, 160 + 110 + 110 + 1000);
        // A unit every leaf loads is in a leaf that does not refer to it.
        t.always.push(0);
        t.units[1].iface_deps.clear();
        let two = leaves_at(&t, &m, &b, &[1]);
        assert_eq!(two[0].estimate.public, 1);
        assert_eq!(two[1].estimate.public, 1);
    }

    #[test]
    fn loading_costs_follow_the_export_what_is_hashed_of_it_and_the_declarations() {
        // 0 public; 1 private with a proof of 90 bytes; 2 private, refers to both.
        let t = table(&[
            (false, 0, 0, 0, &[]),
            (true, 1000, 0, 90, &[]),
            (true, 1000, 0, 50, &[0, 1]),
        ]);
        let m = CostModel {
            load_alloc_per_export_byte: 2.0,
            load_alloc_per_hashed_byte: 10.0,
            load_alloc_per_declaration: 100.0,
            load_heap_per_declaration: 1000.0,
            ..unit_model()
        };
        let b = budgets(u64::MAX, u64::MAX);
        // One leaf: 110 bytes of interface and record per unit, hashed; the two proofs, 140
        // bytes, only decoded. Three declarations.
        let one = &leaves_at(&t, &m, &b, &[])[0].estimate;
        assert_eq!(one.export_bytes, 330 + 140);
        let alloc = 2 * 470 + 10 * 330 + 100 * 3;
        assert_eq!(one.loading, alloc + 470);
        assert_eq!(one.cycles, one.loading + 2000);
        assert_eq!(one.heap, 470 + 3 * 1000);
        // The leaf of unit 2 alone loads unit 1 by its interface: the proof of unit 1 is
        // neither decoded nor hashed there.
        let two = &leaves_at(&t, &m, &b, &[1])[1].estimate;
        assert_eq!(two.export_bytes, 330 + 50);
        assert_eq!(two.loading, (2 * 380 + 10 * 330 + 100 * 3) + 380);
        // A profile that found loading twice as dear scales all three figures.
        let dear = CostModel {
            load_scale: 2.0,
            ..m
        };
        let scaled = &leaves_at(&t, &dear, &b, &[])[0].estimate;
        assert_eq!(scaled.loading, 2 * alloc + 470);
        // The whole export, for that fit: every unit, proofs included.
        assert_eq!(whole_load(&t), (470, 330, 3));
        // A term that a proof and an interface share is hashed, and counted once.
        let mut t = t;
        let shared = t.terms.push(1000, &[]);
        t.units[1].proof_roots.push(shared);
        t.units[2].iface_roots.push(shared);
        assert_eq!(whole_load(&t), (1470, 1330, 3));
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
        // The check of unit 4 looked up unit 2 only: its leaf is given neither 0 nor 1, which
        // unit 2 reaches, nor unit 3, which unit 4 names and never looks up.
        t.by_lookups = true;
        t.units[4].lookups = vec![2];
        let by_lookups = leaves_at(&t, &m, &b, &[1]);
        assert_eq!(
            (
                by_lookups[1].estimate.public,
                by_lookups[1].estimate.assumed
            ),
            (1, 0)
        );
        assert_eq!(by_lookups[1].estimate.export_bytes, 200 + 110);
        // The first leaf looked nothing up, and is not given the unit every leaf was given.
        assert_eq!(by_lookups[0].estimate.export_bytes, 200);
        assert_eq!(by_lookups[0].estimate.public, 0);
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
        // The cutter plans with the same loads, and the unsplit export is whole either way.
        assert_eq!(
            cut(&t, &m, &budgets(600, u64::MAX)).unwrap(),
            leaves_at(&t, &m, &budgets(600, u64::MAX), &[1])
        );
        assert_eq!(whole_load(&t).2, 5);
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
    fn a_unit_over_the_whole_heap_or_the_row_limit_alone_is_refused_by_name() {
        let t = table(&[(true, 500, 0, 90, &[]), (true, 500, 9000, 90, &[])]);
        let m = unit_model();
        let mut b = budgets(u64::MAX, u64::MAX);
        b.heap_alone = 9199;
        let refusal = cut(&t, &m, &b).unwrap_err();
        match &refusal {
            Refusal::UnitTooLarge {
                position,
                name,
                limit,
                needs,
                allowed,
                ..
            } => assert_eq!(
                (*position, name.as_str(), *limit, *needs, *allowed),
                (1, "u1", Limit::Heap, 9200, 9199)
            ),
            other => panic!("{other:?}"),
        }
        // The name is for the private log; the terminal's message does not carry it.
        assert_eq!(refusal.private_name(), Some("u1"));
        assert!(!refusal.public_message().contains("u1"));
        // One byte more of heap and the unit has a leaf of its own.
        b.heap_alone = 9200;
        assert_eq!(ranges(&cut(&t, &m, &b).unwrap()), [0..1, 1..2]);

        // Rows: this model gives one unit of rows per cycle. A unit alone costs 700 cycles.
        let mut b = budgets(u64::MAX, u64::MAX);
        b.row_limit = 699;
        match cut(&t, &m, &b).unwrap_err() {
            Refusal::UnitTooLarge {
                position, limit, ..
            } => assert_eq!((position, limit), (0, Limit::GlobalRows)),
            other => panic!("{other:?}"),
        }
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
            let b = budgets(1000 + next(&mut seed) % 8000, 1000 + next(&mut seed) % 6000);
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
        let any = |_: usize| true;
        assert_eq!(halve(&t, &(0..5), any), Some(3));
        assert_eq!(halve(&t, &(0..2), any), Some(1));
        assert_eq!(halve(&t, &(3..5), any), Some(4));
        // Where the middle is not allowed, the nearest allowed position; the earlier of two.
        assert_eq!(halve(&t, &(0..5), |p| p != 3), Some(2));
        assert_eq!(halve(&t, &(0..5), |p| p == 1), Some(1));
        assert_eq!(halve(&t, &(0..5), |_| false), None);
        // Both halves hold a unit even when the last unit has all the work.
        let t = table(&[u(0), u(0), u(100)]);
        assert_eq!(halve(&t, &(0..3), any), Some(2));
        assert_eq!(halve(&t, &(2..3), any), None);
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
        let lines = describe("split plan", &estimates, &agg, &b);
        assert_eq!(lines.len(), 6);
        assert!(
            lines[0].starts_with("split plan: 2 leaf run(s)"),
            "{}",
            lines[0]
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
        let lines = describe("split plan", &estimates, &agg, &tight);
        assert!(lines[1].ends_with("may not fit one proof)"), "{}", lines[1]);
        let lines = describe("split plan", &estimates, &agg, &b);
        assert!(!lines[2].contains("over the budget"), "{}", lines[2]);
        assert!(lines[1].contains("0.0M of it loading"), "{}", lines[1]);
        assert!(lines[3].contains("2 list entries"), "{}", lines[3]);
        assert!(
            lines[4].contains("of it the leaves loading"),
            "{}",
            lines[4]
        );
        assert!(lines[5].contains("1% fewer to 25% more"), "{}", lines[5]);
        assert!(lines.iter().all(|l| !l.contains("u0") && !l.contains("u1")));
    }
}
