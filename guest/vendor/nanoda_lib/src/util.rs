use crate::env::{DeclarInfo, DeclarMap, DeclarTable, Env, EnvLimit, NotationMap};
use crate::expr::{BinderStyle, Expr, FVarId, SubExprFlags};
use crate::level::Level;
use crate::name::Name;
use crate::pretty_printer::{PpOptions, PrettyPrinter};
use crate::tc::{TcPool, TypeChecker};
use crate::unique_hasher::UniqueHasher;
use indexmap::IndexMap;
use num_bigint::BigUint;
use num_traits::{ identities::Zero };
use num_integer::Integer;
use rustc_hash::FxHasher;
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fs::OpenOptions;
use std::hash::{BuildHasher, BuildHasherDefault};
use std::io::BufReader;
use std::io::BufWriter;
use std::io::Write;
use std::marker::PhantomData;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::ops::{ Shl, Shr };
use std::convert::TryFrom;
use serde::Deserialize;

pub(crate) const fn default_true() -> bool { true }

pub(crate) const fn default_stack_size_bytes() -> usize { 32 * 1024 * 1024 }

/// Compact append-only hash-consed interning set storing a flat `Vec<T>` and a `u32` index table
/// (`hashbrown::HashTable<u32>`). Avoids `IndexSet`'s per-bucket 8-byte `usize` hash field and
/// shrinks hash table slots from `usize` (8B) to `u32` (4B).
pub struct InternSet<T, S> {
    items: Vec<T>,
    table: hashbrown::HashTable<u32>,
    hasher: S,
}

impl<T: std::fmt::Debug, S> std::fmt::Debug for InternSet<T, S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.items.iter()).finish()
    }
}

impl<T, S: Default> InternSet<T, S> {
    pub fn with_hasher() -> Self {
        Self {
            items: Vec::new(),
            table: hashbrown::HashTable::new(),
            hasher: S::default(),
        }
    }

    pub fn with_capacity_and_hasher(cap: usize) -> Self {
        Self {
            items: Vec::with_capacity(cap),
            table: hashbrown::HashTable::with_capacity(cap),
            hasher: S::default(),
        }
    }
}

impl<T, S: std::hash::BuildHasher> InternSet<T, S> {
    #[inline]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    #[inline]
    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.items.iter()
    }

    #[inline]
    pub fn get_index(&self, idx: usize) -> Option<&T> {
        self.items.get(idx)
    }

    #[inline]
    pub fn get_index_of<Q>(&self, key: &Q) -> Option<usize>
    where
        Q: ?Sized + std::hash::Hash + equivalent::Equivalent<T>,
    {
        let hash = self.hasher.hash_one(key);
        let items = &self.items;
        self.table
            .find(hash, |&idx| key.equivalent(&items[idx as usize]))
            .map(|&idx| idx as usize)
    }

    #[inline]
    pub fn insert(&mut self, val: T) -> bool
    where
        T: Eq + std::hash::Hash,
    {
        self.insert_full(val).1
    }

    #[inline]
    pub fn insert_full(&mut self, val: T) -> (usize, bool)
    where
        T: Eq + std::hash::Hash,
    {
        let hash = self.hasher.hash_one(&val);
        let items = &self.items;
        let hasher = &self.hasher;
        match self.table.entry(
            hash,
            |&idx| items[idx as usize] == val,
            |&idx| hasher.hash_one(&items[idx as usize]),
        ) {
            hashbrown::hash_table::Entry::Occupied(occ) => (*occ.get() as usize, false),
            hashbrown::hash_table::Entry::Vacant(vac) => {
                let idx = u32::try_from(self.items.len()).expect("InternSet exceeds u32 capacity");
                self.items.push(val);
                vac.insert(idx);
                (idx as usize, true)
            }
        }
    }

    /// Reset this interning set for reuse across declarations, preserving the first `keep_prefix`
    /// base entries (at most 1: `Name::Anon` or `Level::Zero`). Drops oversized backing buffers
    /// that grew during a huge declaration so small subsequent declarations do not pay `memset`
    /// costs.
    pub fn reset(&mut self, keep_prefix: usize)
    where
        T: Eq + std::hash::Hash,
        S: Default,
    {
        let oversized = (self.items.capacity() > 2048 && self.items.len() < self.items.capacity() / 8)
            || (self.table.capacity() > 2048 && self.items.len() < self.table.capacity() / 8);
        if oversized {
            let mut fresh = Self::with_hasher();
            for item in self.items.drain(..keep_prefix.min(self.items.len())) {
                let _ = fresh.insert_full(item);
            }
            *self = fresh;
            return;
        }
        self.items.truncate(keep_prefix);
        self.table.clear();
        let hasher = &self.hasher;
        let items = &self.items;
        for idx in 0..items.len() {
            let hash = hasher.hash_one(&items[idx]);
            self.table.insert_unique(hash, idx as u32, |&i| hasher.hash_one(&items[i as usize]));
        }
    }
}

/// Contiguous UTF-8 arena-backed string interning set. Eliminates per-string heap allocations
/// and shrinks per-entry metadata from `Cow<str>` (24 bytes) to `(u32, u32)` (8 bytes).
#[derive(Debug)]
pub struct StringInternSet {
    arena: String,
    spans: Vec<(u32, u32)>,
    table: hashbrown::HashTable<u32>,
    hasher: BuildHasherDefault<FxHasher>,
}

impl StringInternSet {
    pub fn new() -> Self {
        Self {
            arena: String::new(),
            spans: Vec::new(),
            table: hashbrown::HashTable::new(),
            hasher: Default::default(),
        }
    }

    pub fn with_capacity(strings: usize, bytes: usize) -> Self {
        Self {
            arena: String::with_capacity(bytes),
            spans: Vec::with_capacity(strings),
            table: hashbrown::HashTable::with_capacity(strings),
            hasher: Default::default(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.spans.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.spans.is_empty()
    }

    #[inline]
    pub fn get_index(&self, idx: usize) -> Option<&str> {
        let &(off, len) = self.spans.get(idx)?;
        let start = off as usize;
        let end = start + len as usize;
        Some(&self.arena[start..end])
    }

    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = &str> + '_ {
        self.spans.iter().map(|&(off, len)| {
            let start = off as usize;
            &self.arena[start..start + len as usize]
        })
    }

    #[inline]
    pub fn get_index_of(&self, s: &str) -> Option<usize> {
        let hash = self.hasher.hash_one(s);
        let arena = &self.arena;
        let spans = &self.spans;
        self.table
            .find(hash, |&idx| {
                let (off, len) = spans[idx as usize];
                let start = off as usize;
                &arena[start..start + len as usize] == s
            })
            .map(|&idx| idx as usize)
    }

    #[inline]
    pub fn insert_str(&mut self, s: &str) -> (usize, bool) {
        let hash = self.hasher.hash_one(s);
        let arena = &self.arena;
        let spans = &self.spans;
        let hasher = &self.hasher;
        match self.table.entry(
            hash,
            |&idx| {
                let (off, len) = spans[idx as usize];
                let start = off as usize;
                &arena[start..start + len as usize] == s
            },
            |&idx| {
                let (off, len) = spans[idx as usize];
                let start = off as usize;
                hasher.hash_one(&arena[start..start + len as usize])
            },
        ) {
            hashbrown::hash_table::Entry::Occupied(occ) => (*occ.get() as usize, false),
            hashbrown::hash_table::Entry::Vacant(vac) => {
                let idx = u32::try_from(self.spans.len()).expect("StringInternSet exceeds u32 capacity");
                let off = u32::try_from(self.arena.len()).expect("StringInternSet arena exceeds 4 GiB");
                let len = u32::try_from(s.len()).expect("string exceeds 4 GiB");
                self.arena.push_str(s);
                self.spans.push((off, len));
                vac.insert(idx);
                (idx as usize, true)
            }
        }
    }

    pub fn reset(&mut self) {
        if self.spans.capacity() > 1024 || self.arena.capacity() > 16384 || self.table.capacity() > 1024 {
            *self = Self::new();
        } else {
            self.arena.clear();
            self.spans.clear();
            self.table.clear();
        }
    }
}

pub(crate) type UniqueIndexSet<A> = InternSet<A, BuildHasherDefault<UniqueHasher>>;
pub(crate) type FxIndexSet<A> = InternSet<A, BuildHasherDefault<FxHasher>>;
pub(crate) type FxIndexMap<K, V> = IndexMap<K, V, BuildHasherDefault<FxHasher>>;
pub(crate) type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;
pub(crate) type FxHashSet<K> = HashSet<K, BuildHasherDefault<FxHasher>>;
pub(crate) type UniqueHashMap<K, V> = HashMap<K, V, BuildHasherDefault<UniqueHasher>>;
pub(crate) type UniqueHashSet<K> = HashSet<K, BuildHasherDefault<UniqueHasher>>;

/// An integer pointer to a kernel item, which can be in either the export file's
/// persistent dag, or the type checking context's temporary dag. The integer pointer
/// is currently 32 bits, which comfortably accommodates mathlib.
///
/// Bit 31 encodes the DagMarker (0 = ExportFile, 1 = TcCtx).
/// Bits 0-30 hold the index into the appropriate dag.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ptr<A> {
    raw: u32,
    ph: PhantomData<A>,
}

/// Bit 31 set indicates TcCtx; cleared indicates ExportFile.
const TC_BIT: u32 = 1 << 31;
/// Mask for the 31-bit index stored in bits 0-30.
const IDX_MASK: u32 = !TC_BIT;

impl<A> Ptr<A> {
    pub(crate) fn from(dag_marker: DagMarker, idx: usize) -> Self {
        let idx_u32 = u32::try_from(idx).unwrap();
        assert!(idx_u32 & TC_BIT == 0, "index {idx} exceeds 31-bit capacity");
        let tag = match dag_marker {
            DagMarker::ExportFile => 0,
            DagMarker::TcCtx => TC_BIT,
        };
        Self { raw: tag | idx_u32, ph: PhantomData }
    }

    #[inline]
    pub fn idx(&self) -> usize { (self.raw & IDX_MASK) as usize }

    #[inline]
    pub(crate) fn raw(&self) -> u32 { self.raw }

    #[inline]
    pub fn is_tc(&self) -> bool { (self.raw & TC_BIT) != 0 }

    #[inline]
    pub(crate) fn dag_marker(&self) -> DagMarker {
        if self.raw & TC_BIT == 0 { DagMarker::ExportFile } else { DagMarker::TcCtx }
    }

    #[inline]
    #[allow(dead_code)]
    pub(crate) fn get_hash(&self) -> u64 { self.raw as u64 }
}

impl<A> std::hash::Hash for Ptr<A> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) { state.write_u64(self.raw as u64) }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DagMarker {
    ExportFile,
    TcCtx,
}

pub(crate) type CowStr<'a> = Cow<'a, str>;
pub type StringPtr<'a> = Ptr<&'a CowStr<'a>>;
pub type LevelsPtr<'a> = Ptr<&'a Arc<[LevelPtr<'a>]>>;
pub type NamePtr<'a> = Ptr<&'a Name<'a>>;
pub type LevelPtr<'a> = Ptr<&'a Level<'a>>;
pub type ExprPtr<'a> = Ptr<&'a Expr<'a>>;
pub type BigUintPtr<'a> = Ptr<&'a BigUint>;

pub(crate) fn new_fx_index_map<K, V>() -> FxIndexMap<K, V> { FxIndexMap::with_hasher(Default::default()) }

pub(crate) fn new_fx_hash_map<K, V>() -> FxHashMap<K, V> { FxHashMap::with_hasher(Default::default()) }

pub(crate) fn new_fx_hash_set<K>() -> FxHashSet<K> { FxHashSet::with_hasher(Default::default()) }

/// Whether a scratch table is dropped instead of cleared before its next use.
///
/// `clear` rewrites one byte for every bucket, so it costs what the table once grew to, not what its
/// last use put in. After one large term, clearing a 64 Ki-bucket table before every small call is
/// 64 KiB of `memset` a call, and about 130 of those fill a Pico chunk on their own. A table that
/// is still well filled is kept, so back-to-back large terms do not grow it again.
fn scratch_is_oversized(capacity: usize, len: usize) -> bool { capacity > 1024 && capacity / 8 > len }

/// Empties a per-call cache at a cost that follows its last use; see [`scratch_is_oversized`].
pub(crate) fn reset_scratch_map<K, V>(map: &mut FxHashMap<K, V>) {
    if scratch_is_oversized(map.capacity(), map.len()) {
        *map = new_fx_hash_map();
    } else {
        map.clear();
    }
}

/// [`reset_scratch_map`] for a `UniqueHashMap`.
pub(crate) fn reset_unique_map<K, V>(map: &mut UniqueHashMap<K, V>) {
    if scratch_is_oversized(map.capacity(), map.len()) {
        *map = new_unique_hash_map();
    } else {
        map.clear();
    }
}

/// [`reset_scratch_map`] for a `UniqueHashSet`.
pub(crate) fn reset_unique_set<K>(set: &mut UniqueHashSet<K>) {
    if scratch_is_oversized(set.capacity(), set.len()) {
        *set = new_unique_hash_set();
    } else {
        set.clear();
    }
}

/// [`reset_scratch_map`] for a set.
#[allow(dead_code)]
pub(crate) fn reset_scratch_set<K>(set: &mut FxHashSet<K>) {
    if scratch_is_oversized(set.capacity(), set.len()) {
        *set = new_fx_hash_set();
    } else {
        set.clear();
    }
}

/// [`reset_scratch_map`] for a scratch stack `Vec`: drops oversized buffers (`> 1024`) so one deep
/// term does not pin large capacity across small calls, while keeping common stack buffers hot.
#[inline]
pub(crate) fn reset_scratch_vec<T>(v: &mut Vec<T>) {
    if v.capacity() > 1024 {
        *v = Vec::new();
    } else {
        v.clear();
    }
}

#[allow(dead_code)]
pub(crate) fn new_fx_index_set<K>() -> FxIndexSet<K> { FxIndexSet::with_hasher() }
#[allow(dead_code)]
pub(crate) fn new_unique_index_set<K>() -> UniqueIndexSet<K> { UniqueIndexSet::with_hasher() }

pub(crate) fn new_unique_hash_map<K, V>() -> UniqueHashMap<K, V> { UniqueHashMap::with_hasher(Default::default()) }
pub(crate) fn new_unique_hash_set<K>() -> UniqueHashSet<K> { UniqueHashSet::with_hasher(Default::default()) }

/// Pack `(ExprPtr, u16)` into a single `u64` key for `UniqueHashMap` lookup.
#[inline]
pub(crate) fn pack_expr_u16<T>(e: Ptr<T>, off: u16) -> u64 {
    // Hashbrown uses the low bits for the initial bucket. Include the expression
    // index there even when many cache entries have the same binder offset.
    (u64::from(off) << 32) | u64::from(e.raw() ^ u32::from(off))
}

/// Pack an ordered `(ExprPtr, ExprPtr)` pair into a single `u64` key for `UniqueHashSet` lookup.
#[inline]
pub(crate) fn pack_expr_pair<T>(x: Ptr<T>, y: Ptr<T>) -> u64 {
    let x = x.raw();
    let low = x.wrapping_mul(0x9e37_79b9) ^ y.raw();
    (u64::from(x) << 32) | u64::from(low)
}

/// Convenience macro for creating a 64 bit hash.
#[macro_export]
macro_rules! hash64 {
    ( $( $x:expr ),* ) => {
        {
            use std::hash::{ Hash, Hasher };
            let mut hasher = rustc_hash::FxHasher::default();
            $(
                ($x).hash(&mut hasher);
            )*
            hasher.finish()
        }
    };
}

/// The implementation of natural number subtraction used in the kernel extension
/// for nat literals.
///
/// This is different from the subtraction defined for `BigUint` in that we saturate
/// at zero if y > x
pub(crate) fn nat_sub(x: BigUint, y: BigUint) -> BigUint {
    if y > x {
        BigUint::zero()
    } else {
        x - y
    }
}

/// The implementation of natural number division used in the kernel extension
/// for nat literals.
///
/// This is different from the division defined for `BigUint` in that division
/// by zero is an error for `BigUint`, but in Lean, it returns 0.
pub(crate) fn nat_div(x: BigUint, y: BigUint) -> BigUint {
    if y.is_zero() {
        BigUint::zero()
    } else {
        x / y
    }
}

/// The implementation of natural number mod used in the kernel extension
/// for nat literals.
pub(crate) fn nat_mod(x: BigUint, y: BigUint) -> BigUint {
    if y.is_zero() {
        x
    } else {
        x % y
    }
}

pub(crate) fn nat_gcd(x: &BigUint, y: &BigUint) -> BigUint {
    x.gcd(y)
}

pub(crate) fn nat_xor(x: &BigUint, y: &BigUint) -> BigUint {
    x ^ y
}

pub(crate) fn nat_shl(x: BigUint, y: BigUint) -> BigUint {
    if x.is_zero() {
        return x;
    } 

    x.shl(u64::try_from(&y).expect("nat_shl: shift count exceeds u64::MAX"))
}

pub(crate) fn nat_shr(x: BigUint, y: BigUint) -> BigUint {
    if y >= BigUint::from(x.bits()) {
        return BigUint::zero();
    }

    x.shr(u64::try_from(&y).unwrap())
}

pub(crate) fn nat_land(x: BigUint, y: BigUint) -> BigUint {
    x & y
}
pub(crate) fn nat_lor(x: BigUint, y: BigUint) -> BigUint {
    x | y
}

pub struct ExprCache<'t> {
    /// Caches packed `(e, offset) |-> output` for instantiation. Reset before every new `inst`.
    pub(crate) inst_cache: UniqueHashMap<u64, ExprPtr<'t>>,
    /// Caches `(e, ks, vs) |-> output` for level substitution.
    pub(crate) subst_cache: FxHashMap<(ExprPtr<'t>, LevelsPtr<'t>, LevelsPtr<'t>), ExprPtr<'t>>,
    pub(crate) dsubst_cache: FxHashMap<(ExprPtr<'t>, LevelsPtr<'t>, LevelsPtr<'t>), ExprPtr<'t>>,
    /// Caches packed `(e, offset) |-> output` for abstraction (re-binding free variables).
    pub(crate) abstr_cache: UniqueHashMap<u64, ExprPtr<'t>>,
    /// A cache for `(expr, starting deBruijn level, current deBruijn level)`.
    pub(crate) abstr_cache_levels: FxHashMap<(ExprPtr<'t>, u16, u16), ExprPtr<'t>>,
    pub(crate) alpha_eq_visited: UniqueHashSet<SortedPair<'t>>,
    pub(crate) alpha_eq_todo: Vec<(ExprPtr<'t>, ExprPtr<'t>)>,
    pub(crate) inst_stack: Vec<(ExprPtr<'t>, u16, bool)>,
    pub(crate) abstr_levels_stack: Vec<(ExprPtr<'t>, u16, bool)>,
    pub(crate) abstr_stack: Vec<(ExprPtr<'t>, u16, bool)>,
    pub(crate) subst_stack: Vec<(ExprPtr<'t>, bool)>,
}

impl<'t> ExprCache<'t> {
    pub(crate) fn new() -> Self {
        Self {
            inst_cache: new_unique_hash_map(),
            abstr_cache: new_unique_hash_map(),
            subst_cache: new_fx_hash_map(),
            dsubst_cache: new_fx_hash_map(),
            abstr_cache_levels: new_fx_hash_map(),
            alpha_eq_visited: new_unique_hash_set(),
            alpha_eq_todo: Vec::new(),
            inst_stack: Vec::new(),
            abstr_levels_stack: Vec::new(),
            abstr_stack: Vec::new(),
            subst_stack: Vec::new(),
        }
    }

    pub(crate) fn reset_all(&mut self) {
        reset_unique_map(&mut self.inst_cache);
        reset_unique_map(&mut self.abstr_cache);
        reset_scratch_map(&mut self.subst_cache);
        reset_scratch_map(&mut self.dsubst_cache);
        reset_scratch_map(&mut self.abstr_cache_levels);
        reset_unique_set(&mut self.alpha_eq_visited);
        reset_scratch_vec(&mut self.alpha_eq_todo);
        reset_scratch_vec(&mut self.inst_stack);
        reset_scratch_vec(&mut self.abstr_levels_stack);
        reset_scratch_vec(&mut self.abstr_stack);
        reset_scratch_vec(&mut self.subst_stack);
    }
}

/// Reusable per-declaration checking workspace (temporary `LeanDag`, `ExprCache`, `TcCache`,
/// and `TypeChecker` evaluation stack + state pools) held across declarations to avoid
/// per-declaration table construction/teardown and allocator bucket fragmentation.
pub struct CheckerWorkspace {
    pub(crate) dag: LeanDag<'static>,
    pub(crate) expr_cache: ExprCache<'static>,
    pub(crate) tc_cache: TcCache<'static>,
    pub(crate) tc_pool: TcPool<'static>,
}

impl CheckerWorkspace {
    fn new(config: &Config) -> Self {
        Self {
            dag: LeanDag::new(config),
            expr_cache: ExprCache::new(),
            tc_cache: TcCache::new(),
            tc_pool: TcPool::new(),
        }
    }

    pub(crate) fn reset(&mut self) {
        self.dag.reset();
        self.expr_cache.reset_all();
        self.tc_cache.reset();
        self.tc_pool.reset();
    }
}

pub struct ExportFile<'p> {
    /// The underlying storage for `Name`, `Level`, and `Expr` items (and Strings).
    pub(crate) dag: LeanDag<'p>,
    /// Declarations from the export file, indexed by export order and `O(1)` by `NamePtr`.
    pub declars: DeclarTable<'p>,
    /// Notations from the export file
    pub notations: NotationMap<'p>,
    /// Cached names for convenience (`Quot`, `Nat`, etc.)
    pub name_cache: NameCache<'p>,
    /// Cached kernel `ExprPtr` / `LevelsPtr` constants present in `dag` for `O(1)` lookup.
    pub(crate) const_cache: ConstCache<'p>,
    pub config: Config,
    // Information used for setting EnvLimit during inductive checking.
    pub mutual_block_sizes: FxHashMap<NamePtr<'p>, (usize, usize)>,
    pub ind_name_to_recursor_names: FxHashMap<NamePtr<'p>, FxHashSet<NamePtr<'p>>>
}

impl<'p> ExportFile<'p> {
    pub fn new_env(&self, env_limit: EnvLimit<'p>) -> Env<'_, '_> { Env::new(&self.declars, &self.notations, env_limit) }

    /// Create a reusable workspace for checking declarations of this export file.
    pub fn new_workspace(&self) -> CheckerWorkspace {
        CheckerWorkspace::new(&self.config)
    }

    /// Run `f` with a `TypeChecker` backed by reusable workspace `ws`. Always resets `ws` on
    /// exit (including unwind on panic), leaving every table empty / at its base sentinel.
    pub(crate) fn with_workspace<F, A>(
        &self,
        ws: &mut CheckerWorkspace,
        env_limit: EnvLimit<'p>,
        declar_info: Option<DeclarInfo<'p>>,
        f: F,
    ) -> A
    where
        F: FnOnce(&mut TypeChecker<'_, '_, 'p>) -> A,
    {
        // Always reset the workspace on scope exit (normal return or panic unwind).
        struct ResetOnDrop<'w>(&'w mut CheckerWorkspace);
        impl Drop for ResetOnDrop<'_> {
            fn drop(&mut self) {
                self.0.reset();
            }
        }
        let guard = ResetOnDrop(ws);
        // A caller can reuse a workspace from an export with a different configuration.
        match (self.config.nat_extension, &mut guard.0.dag.bignums) {
            (true, slot @ None) => *slot = Some(FxIndexSet::with_hasher()),
            (false, slot @ Some(_)) => *slot = None,
            _ => {}
        }

        // SAFETY: `LeanDag`, `ExprCache`, `TcCache`, and `TcPool` hold no borrowed references
        // (strings are owned by `StringInternSet`, and every `Ptr<'a>` is a `u32` +
        // `PhantomData`). `dag_mut` is the sole reference to `guard.0.dag` during the inner block
        // and is dropped before `guard` resets `guard.0` on exit.
        let expr_cache = std::mem::replace(&mut guard.0.expr_cache, ExprCache::new());
        let tc_cache = std::mem::replace(&mut guard.0.tc_cache, TcCache::new());
        let tc_pool = std::mem::replace(&mut guard.0.tc_pool, TcPool::new());
        let dag_ptr: *mut LeanDag<'static> = &mut guard.0.dag;

        let (out, expr_cache, tc_cache, tc_pool) = {
            let dag_ref = unsafe { &mut *(dag_ptr as *mut LeanDag<'_>) };
            let mut ctx = TcCtx::new_with_cache(self, dag_ref, expr_cache);
            let env = self.new_env(env_limit);
            let mut tc =
                TypeChecker::new_with_workspace(&mut ctx, &env, declar_info, tc_cache, tc_pool);
            let out = f(&mut tc);
            let (tc_cache, tc_pool) = tc.into_workspace();
            let expr_cache = ctx.into_expr_cache();
            (
                out,
                unsafe { std::mem::transmute::<ExprCache<'_>, ExprCache<'static>>(expr_cache) },
                unsafe { std::mem::transmute::<TcCache<'_>, TcCache<'static>>(tc_cache) },
                unsafe { std::mem::transmute::<TcPool<'_>, TcPool<'static>>(tc_pool) },
            )
        };

        guard.0.expr_cache = expr_cache;
        guard.0.tc_cache = tc_cache;
        guard.0.tc_pool = tc_pool;
        out
    }

    /// Number of expressions stored in the parsed export DAG.
    #[inline]
    pub fn expr_count(&self) -> usize {
        self.dag.exprs.len()
    }

    pub fn with_ctx<F, A>(&self, f: F) -> A
    where
        F: FnOnce(&mut TcCtx<'_, 'p>) -> A, {
        let mut dag = LeanDag::new(&self.config);
        let mut ctx = TcCtx::new(self, &mut dag);
        f(&mut ctx)
    }

    pub fn with_tc<F, A>(&self, env_limit: EnvLimit, f: F) -> A
    where
        F: FnOnce(&mut TypeChecker<'_, '_, 'p>) -> A, {
        let mut dag = LeanDag::new(&self.config);
        let mut ctx = TcCtx::new(self, &mut dag);
        let env = self.new_env(env_limit);
        let mut tc = TypeChecker::new(&mut ctx, &env, None);
        f(&mut tc)
    }

    pub fn with_tc_and_declar<F, A>(&self, d: crate::env::DeclarInfo<'p>, f: F) -> A
    where
        F: FnOnce(&mut TypeChecker<'_, '_, 'p>) -> A, {
        let mut dag = LeanDag::new(&self.config);
        let mut ctx = TcCtx::new(self, &mut dag);
        let env = self.new_env(EnvLimit::ByName(d.name));
        let mut tc = TypeChecker::new(&mut ctx, &env, Some(d));
        f(&mut tc)
    }

    pub fn with_pp<F, A>(&self, f: F) -> A
    where
        F: FnOnce(&mut PrettyPrinter<'_, '_, 'p>) -> A, {
        self.with_ctx(|ctx| ctx.with_pp(f))
    }
}

/// A structure representing the memory context used for an individual `TypeChecker`.
pub struct TcCtx<'t, 'p> {
    //anchor: PhantomData<&'t AnchorZst>,
    /// Each type checker's context shares an immutable reference to the structured contents of
    /// the export file, and some additional information taken from the export file.
    pub(crate) export_file: &'t ExportFile<'p>,
    /// The underlying storage for temporary `Name`, `Level`, and `Expr`` items created while
    /// type checking a declaration. These are dropped once the declaration is verified, since
    /// they are no longer needed.
    pub(crate) dag: &'t mut LeanDag<'t>,
    /// Non-monotonic counter showing the current deBruijn level (which is also the number
    /// of binders that are open above us). When a binder is opened and traversed under, this
    /// counter is incremented. When the binder is closed again, this counter is decremented.
    pub(crate) dbj_level_counter: u16,
    /// Monotonically increasing counter for unique free variables. Any two free variables created
    /// with the `mk_unique` constructor are unique within their `(ExportFile, TcCtx)` pair.
    pub(crate) unique_counter: u32,
    /// A cache for instantiation, free variable abstraction, and level substitution
    pub(crate) expr_cache: ExprCache<'t>,
    pub(crate) eager_mode: bool
}

impl<'t, 'p: 't> TcCtx<'t, 'p> {
    pub fn new(export_file: &'t ExportFile<'p>, tdag: &'t mut LeanDag<'t>) -> Self {
        Self::new_with_cache(export_file, tdag, ExprCache::new())
    }

    pub(crate) fn new_with_cache(
        export_file: &'t ExportFile<'p>,
        tdag: &'t mut LeanDag<'t>,
        expr_cache: ExprCache<'t>,
    ) -> Self {
        Self {
            export_file,
            dag: tdag,
            dbj_level_counter: 0u16,
            unique_counter: 0u32,
            expr_cache,
            eager_mode: false,
        }
    }

    pub(crate) fn into_expr_cache(self) -> ExprCache<'t> {
        self.expr_cache
    }

    pub fn with_tc<F, A>(&mut self, env_limit: EnvLimit<'p>, f: F) -> A
    where
        F: FnOnce(&mut TypeChecker<'_, 't, 'p>) -> A, {
        let env = self.export_file.new_env(env_limit);
        let mut tc = TypeChecker::new(self, &env, None);
        f(&mut tc)
    }

    pub fn with_tc_and_env_ext<'x, F, A>(&mut self, env_ext: &'x DeclarMap<'t>, env_limit: EnvLimit<'p>, f: F) -> A
    where
        F: FnOnce(&mut TypeChecker<'_, 't, 'p>) -> A, {
        let env = crate::env::Env::new_w_temp_ext(&self.export_file.declars, Some(env_ext), &self.export_file.notations, env_limit);
        let mut tc = TypeChecker::new(self, &env, None);
        f(&mut tc)
    }

    pub fn with_pp<F, A>(&mut self, f: F) -> A
    where
        F: FnOnce(&mut PrettyPrinter<'_, 't, 'p>) -> A, {
        f(&mut PrettyPrinter::new(self))
    }

    pub fn read_name(&self, p: NamePtr<'t>) -> Name<'t> {
        match p.dag_marker() {
            DagMarker::ExportFile => self.export_file.dag.names.get_index(p.idx()).copied().unwrap(),
            DagMarker::TcCtx => self.dag.names.get_index(p.idx()).copied().unwrap(),
        }
    }

    /// Convenience function for reading two items as a tuple.
    pub fn read_name_pr(&self, p: NamePtr<'t>, q: NamePtr<'t>) -> (Name<'t>, Name<'t>) {
        (self.read_name(p), self.read_name(q))
    }

    pub fn read_level(&self, p: LevelPtr<'t>) -> Level<'t> {
        match p.dag_marker() {
            DagMarker::ExportFile => self.export_file.dag.levels.get_index(p.idx()).copied().unwrap(),
            DagMarker::TcCtx => self.dag.levels.get_index(p.idx()).copied().unwrap(),
        }
    }

    /// Convenience function for reading two items as a tuple.
    pub fn read_level_pair(&self, a: LevelPtr<'t>, x: LevelPtr<'t>) -> (Level<'t>, Level<'t>) {
        (self.read_level(a), self.read_level(x))
    }

    pub fn read_expr(&self, p: ExprPtr<'t>) -> Expr<'t> {
        match p.dag_marker() {
            DagMarker::ExportFile => self.export_file.dag.exprs.get_index(p.idx()).copied().unwrap(),
            DagMarker::TcCtx => self.dag.exprs.get_index(p.idx()).copied().unwrap(),
        }
    }

    /// Convenience function for reading two items as a tuple.
    pub fn read_expr_pair(&self, a: ExprPtr<'t>, x: ExprPtr<'t>) -> (Expr<'t>, Expr<'t>) {
        (self.read_expr(a), self.read_expr(x))
    }

    pub fn read_string(&self, p: StringPtr<'t>) -> &str {
        match p.dag_marker() {
            DagMarker::ExportFile => self.export_file.dag.strings.get_index(p.idx()).unwrap(),
            DagMarker::TcCtx => self.dag.strings.get_index(p.idx()).unwrap(),
        }
    }

    pub fn read_bignum(&self, p: BigUintPtr<'t>) -> Option<&BigUint> {
        match p.dag_marker() {
            DagMarker::ExportFile => Some(self.export_file.dag.bignums.as_ref()?.get_index(p.idx()).unwrap()),
            DagMarker::TcCtx => Some(self.dag.bignums.as_ref()?.get_index(p.idx()).unwrap()),
        }
    }

    pub fn read_levels(&self, p: LevelsPtr<'t>) -> Arc<[LevelPtr<'t>]> {
        match p.dag_marker() {
            DagMarker::ExportFile => self.export_file.dag.uparams.get_index(p.idx()).cloned().unwrap(),
            DagMarker::TcCtx => self.dag.uparams.get_index(p.idx()).cloned().unwrap(),
        }
    }

    #[inline]
    pub fn read_levels_slice(&self, p: LevelsPtr<'t>) -> &[LevelPtr<'t>] {
        match p.dag_marker() {
            DagMarker::ExportFile => self.export_file.dag.uparams.get_index(p.idx()).unwrap().as_ref(),
            DagMarker::TcCtx => self.dag.uparams.get_index(p.idx()).unwrap().as_ref(),
        }
    }

    /// Store a `Name`, getting back a pointer to the allocated item. If the item was
    /// already stored, forego the allocation and return a pointer to the previously inserted
    /// element. Checks the longer-lived storage first unless a child pointer lives in `TcCtx`
    /// (in which case `export_file.dag` cannot possibly contain `n`).
    pub fn alloc_name(&mut self, n: Name<'t>) -> NamePtr<'t> {
        let tc_only = match n {
            Name::Anon => false,
            Name::Str(pfx, sfx, _) => pfx.is_tc() || sfx.is_tc(),
            Name::Num(pfx, _, _) => pfx.is_tc(),
        };
        if !tc_only {
            if let Some(idx) = self.export_file.dag.names.get_index_of(&n) {
                return Ptr::from(DagMarker::ExportFile, idx);
            }
        }
        Ptr::from(DagMarker::TcCtx, self.dag.names.insert_full(n).0)
    }

    /// Store a `Level`, getting back a pointer to the allocated item. Skips probing
    /// `export_file.dag` whenever a direct child pointer lives in `TcCtx`.
    pub fn alloc_level(&mut self, l: Level<'t>) -> LevelPtr<'t> {
        let tc_only = match l {
            Level::Zero => false,
            Level::Succ(a, _) => a.is_tc(),
            Level::Max(a, b, _) | Level::IMax(a, b, _) => a.is_tc() || b.is_tc(),
            Level::Param(n, _) => n.is_tc(),
        };
        if !tc_only {
            if let Some(idx) = self.export_file.dag.levels.get_index_of(&l) {
                return Ptr::from(DagMarker::ExportFile, idx);
            }
        }
        Ptr::from(DagMarker::TcCtx, self.dag.levels.insert_full(l).0)
    }

    /// Store an `Expr`, getting back a pointer to the allocated item. Skips probing
    /// `export_file.dag` whenever the node contains free variables or any child pointer lives in
    /// `TcCtx` — such nodes cannot exist in the parsed export file.
    pub fn alloc_expr(&mut self, e: Expr<'t>) -> ExprPtr<'t> {
        let tc_only = match e {
            Expr::Local { .. } | Expr::LetLocal { .. } => true,
            Expr::Var { .. } => false,
            Expr::Sort { level, .. } => level.is_tc(),
            Expr::Const { name, levels, .. } => name.is_tc() || levels.is_tc(),
            Expr::App { fun, arg, has_fvars, .. } => has_fvars || fun.is_tc() || arg.is_tc(),
            Expr::Pi { binder_name, binder_type, body, has_fvars, .. }
            | Expr::Lambda { binder_name, binder_type, body, has_fvars, .. } => {
                has_fvars || binder_name.is_tc() || binder_type.is_tc() || body.is_tc()
            }
            Expr::Let { binder_name, binder_type, val, body, flags, .. } => {
                flags.has_fvars() || binder_name.is_tc() || binder_type.is_tc() || val.is_tc() || body.is_tc()
            }
            Expr::Proj { ty_name, structure, has_fvars, .. } => {
                has_fvars || ty_name.is_tc() || structure.is_tc()
            }
            Expr::NatLit { ptr } => ptr.is_tc(),
            Expr::StringLit { ptr } => ptr.is_tc(),
        };
        if !tc_only {
            if let Some(idx) = self.export_file.dag.exprs.get_index_of(&e) {
                return Ptr::from(DagMarker::ExportFile, idx);
            }
        }
        Ptr::from(DagMarker::TcCtx, self.dag.exprs.insert_full(e).0)
    }

    /// Store a string, getting back a pointer to the allocated item. Checks the longer-lived
    /// storage first.
    pub(crate) fn alloc_string(&mut self, s: impl AsRef<str>) -> StringPtr<'t> {
        let s = s.as_ref();
        if let Some(idx) = self.export_file.dag.strings.get_index_of(s) {
            Ptr::from(DagMarker::ExportFile, idx)
        } else {
            Ptr::from(DagMarker::TcCtx, self.dag.strings.insert_str(s).0)
        }
    }

    /// Store a `BigUint` (a bignum), getting back a pointer to the allocated item. If the item was
    /// already stored, forego the allocation and return a pointer to the previously inserted
    /// element. Checks the longer-lived storage first.
    ///
    /// Used for Nat literals.
    pub(crate) fn alloc_bignum(&mut self, n: BigUint) -> Option<BigUintPtr<'t>> {
        if let Some(idx) = self.export_file.dag.bignums.as_ref()?.get_index_of(&n) {
            Some(Ptr::from(DagMarker::ExportFile, idx))
        } else {
            Some(Ptr::from(DagMarker::TcCtx, self.dag.bignums.as_mut()?.insert_full(n).0))
        }
    }

    /// Store a sequence of `Level` items, getting back a pointer to the allocated sequence.
    /// Skips probing `export_file.dag` whenever any element lives in `TcCtx`.
    pub fn alloc_levels(&mut self, ls: Arc<[LevelPtr<'t>]>) -> LevelsPtr<'t> {
        if !ls.iter().any(|l| l.is_tc()) {
            if let Some(idx) = self.export_file.dag.uparams.get_index_of(&ls) {
                return Ptr::from(DagMarker::ExportFile, idx);
            }
        }
        Ptr::from(DagMarker::TcCtx, self.dag.uparams.insert_full(ls).0)
    }

    /// Store a sequence of `Level` items, probing with a slice first. Skips probing
    /// `export_file.dag` whenever any element lives in `TcCtx`.
    pub fn alloc_levels_slice(&mut self, ls: &[LevelPtr<'t>]) -> LevelsPtr<'t> {
        if ls.is_empty() {
            if let Some(p) = self.export_file.const_cache.empty_levels {
                return p;
            }
        }
        if !ls.iter().any(|l| l.is_tc()) {
            if let Some(idx) = self.export_file.dag.uparams.get_index_of(ls) {
                return Ptr::from(DagMarker::ExportFile, idx);
            }
        }
        if let Some(idx) = self.dag.uparams.get_index_of(ls) {
            Ptr::from(DagMarker::TcCtx, idx)
        } else {
            Ptr::from(DagMarker::TcCtx, self.dag.uparams.insert_full(Arc::from(ls)).0)
        }
    }

    /// A constructor for the anonymous name.
    pub fn anonymous(&self) -> NamePtr<'t> { self.export_file.dag.anonymous() }

    pub fn str(&mut self, pfx: NamePtr<'t>, sfx: StringPtr<'t>) -> NamePtr<'t> {
        let hash = hash64!(crate::name::STR_HASH, pfx, sfx);
        self.alloc_name(Name::Str(pfx, sfx, hash))
    }

    pub fn str1_owned(&mut self, s: String) -> NamePtr<'t> {
        let anon = self.alloc_name(Name::Anon);
        let s = self.alloc_string(CowStr::Owned(s));
        self.str(anon, s)
    }

    pub fn str1(&mut self, s: &'static str) -> NamePtr<'t> {
        let anon = self.alloc_name(Name::Anon);
        let s = self.alloc_string(CowStr::Borrowed(s));
        self.str(anon, s)
    }

    pub fn str2(&mut self, s1: &'static str, s2: &'static str) -> NamePtr<'t> {
        let s1 = self.alloc_string(CowStr::Borrowed(s1));
        let s2 = self.alloc_string(CowStr::Borrowed(s2));
        let n = self.anonymous();
        let n = self.str(n, s1);
        self.str(n, s2)
    }

    pub fn zero(&self) -> LevelPtr<'t> { self.export_file.dag.zero() }

    pub fn num(&mut self, pfx: NamePtr<'t>, sfx: u64) -> NamePtr<'t> {
        let hash = hash64!(crate::name::NUM_HASH, pfx, sfx);
        self.alloc_name(Name::Num(pfx, sfx, hash))
    }

    pub fn succ(&mut self, l: LevelPtr<'t>) -> LevelPtr<'t> {
        let hash = hash64!(crate::level::SUCC_HASH, l);
        self.alloc_level(Level::Succ(l, hash))
    }

    pub fn max(&mut self, l: LevelPtr<'t>, r: LevelPtr<'t>) -> LevelPtr<'t> {
        let hash = hash64!(crate::level::MAX_HASH, l, r);
        self.alloc_level(Level::Max(l, r, hash))
    }
    pub fn imax(&mut self, l: LevelPtr<'t>, r: LevelPtr<'t>) -> LevelPtr<'t> {
        let hash = hash64!(crate::level::IMAX_HASH, l, r);
        self.alloc_level(Level::IMax(l, r, hash))
    }
    pub fn param(&mut self, n: NamePtr<'t>) -> LevelPtr<'t> {
        let hash = hash64!(crate::level::PARAM_HASH, n);
        self.alloc_level(Level::Param(n, hash))
    }

    pub fn mk_var(&mut self, dbj_idx: u16) -> ExprPtr<'t> {
        self.alloc_expr(Expr::Var { dbj_idx })
    }

    pub fn mk_sort(&mut self, level: LevelPtr<'t>) -> ExprPtr<'t> {
        let has_univ_params = self.level_has_param(level);
        self.alloc_expr(Expr::Sort { level, has_univ_params })
    }

    pub fn mk_const(&mut self, name: NamePtr<'t>, levels: LevelsPtr<'t>) -> ExprPtr<'t> {
        let has_univ_params = self.levels_have_param(levels);
        self.alloc_expr(Expr::Const { name, levels, has_univ_params })
    }

    pub fn mk_app(&mut self, fun: ExprPtr<'t>, arg: ExprPtr<'t>) -> ExprPtr<'t> {
        let num_loose_bvars = self.num_loose_bvars(fun).max(self.num_loose_bvars(arg));
        let has_fvars = self.has_fvars(fun) || self.has_fvars(arg);
        let has_univ_params = self.has_univ_params(fun) || self.has_univ_params(arg);
        self.alloc_expr(Expr::App { fun, arg, num_loose_bvars, has_fvars, has_univ_params })
    }

    pub fn mk_lambda(
        &mut self,
        binder_name: NamePtr<'t>,
        binder_style: BinderStyle,
        binder_type: ExprPtr<'t>,
        body: ExprPtr<'t>,
    ) -> ExprPtr<'t> {
        let num_loose_bvars = self.num_loose_bvars(binder_type).max(self.num_loose_bvars(body).saturating_sub(1));
        let has_fvars = self.has_fvars(binder_type) || self.has_fvars(body);
        let has_univ_params = self.has_univ_params(binder_type) || self.has_univ_params(body);
        self.alloc_expr(Expr::Lambda { binder_name, binder_style, binder_type, body, num_loose_bvars, has_fvars, has_univ_params })
    }

    pub fn mk_pi(
        &mut self,
        binder_name: NamePtr<'t>,
        binder_style: BinderStyle,
        binder_type: ExprPtr<'t>,
        body: ExprPtr<'t>,
    ) -> ExprPtr<'t> {
        let num_loose_bvars = self.num_loose_bvars(binder_type).max(self.num_loose_bvars(body).saturating_sub(1));
        let has_fvars = self.has_fvars(binder_type) || self.has_fvars(body);
        let has_univ_params = self.has_univ_params(binder_type) || self.has_univ_params(body);
        self.alloc_expr(Expr::Pi { binder_name, binder_style, binder_type, body, num_loose_bvars, has_fvars, has_univ_params })
    }

    pub fn mk_let(
        &mut self,
        binder_name: NamePtr<'t>,
        binder_type: ExprPtr<'t>,
        val: ExprPtr<'t>,
        body: ExprPtr<'t>,
        nondep: bool
    ) -> ExprPtr<'t> {
        let num_loose_bvars = self
            .num_loose_bvars(binder_type)
            .max(self.num_loose_bvars(val).max(self.num_loose_bvars(body).saturating_sub(1)));
        let has_fvars = self.has_fvars(binder_type) || self.has_fvars(val) || self.has_fvars(body);
        let has_univ_params = self.has_univ_params(binder_type) || self.has_univ_params(val) || self.has_univ_params(body);
        let flags = SubExprFlags::new(has_fvars, has_univ_params, nondep);
        self.alloc_expr(Expr::Let { binder_name, binder_type, val, body, num_loose_bvars, flags })
    }

    pub fn mk_proj(&mut self, ty_name: NamePtr<'t>, idx: usize, structure: ExprPtr<'t>) -> ExprPtr<'t> {
        let idx = u32::try_from(idx).expect("projection index exceeds u32::MAX");
        let num_loose_bvars = self.num_loose_bvars(structure);
        let has_fvars = self.has_fvars(structure);
        let has_univ_params = self.has_univ_params(structure);
        self.alloc_expr(Expr::Proj { ty_name, idx, structure, num_loose_bvars, has_fvars, has_univ_params })
    }

    pub fn mk_string_lit(&mut self, string_ptr: StringPtr<'t>) -> Option<ExprPtr<'t>> {
        if !self.export_file.config.string_extension {
            return None
        }
        Some(self.alloc_expr(Expr::StringLit { ptr: string_ptr }))
    }

    pub fn mk_string_lit_quick(&mut self, s: impl AsRef<str>) -> Option<ExprPtr<'t>> {
        if !self.export_file.config.string_extension {
            return None
        }
        let string_ptr = self.alloc_string(s);
        self.mk_string_lit(string_ptr)
    }

    pub fn mk_nat_lit(&mut self, num_ptr: BigUintPtr<'t>) -> Option<ExprPtr<'t>> {
        if !self.export_file.config.nat_extension {
            return None
        }
        Some(self.alloc_expr(Expr::NatLit { ptr: num_ptr }))
    }

    /// Shortcut to make an `Expr::NatLit` directly from a `BigUint`, rather than
    /// going `alloc_bignum` and `mk_nat_lit`
    pub fn mk_nat_lit_quick(&mut self, n: BigUint) -> Option<ExprPtr<'t>> {
        let num_ptr = self.alloc_bignum(n)?;
        self.mk_nat_lit(num_ptr)
    }

    /// Construct a free variable expression representing a deBruijn level, and
    /// increment the context's counter.
    pub fn mk_dbj_level(
        &mut self,
        binder_name: NamePtr<'t>,
        binder_style: BinderStyle,
        binder_type: ExprPtr<'t>,
    ) -> ExprPtr<'t> {
        let level = self.dbj_level_counter;
        self.dbj_level_counter += 1;
        let id = FVarId::DbjLevel(level);
        let has_univ_params = self.has_univ_params(binder_type);
        self.alloc_expr(Expr::Local { binder_name, binder_style, binder_type, id, has_univ_params })
    }

    /// Open a `let` binder: a free variable at the next deBruijn level that carries the
    /// binder's declared type and its value, and increment the context's counter.
    pub fn mk_dbj_let_level(
        &mut self,
        binder_name: NamePtr<'t>,
        binder_type: ExprPtr<'t>,
        val: ExprPtr<'t>,
    ) -> ExprPtr<'t> {
        let level = self.dbj_level_counter;
        self.dbj_level_counter += 1;
        let has_univ_params = self.has_univ_params(binder_type) || self.has_univ_params(val);
        self.alloc_expr(Expr::LetLocal { binder_name, binder_type, val, level, has_univ_params })
    }

    /// Construct a free variable expression representing a deBruijn level, reusing
    /// a particular level counter, and without incrementing the context's counter for
    /// open binders.
    pub fn remake_dbj_level(
        &mut self,
        binder_name: NamePtr<'t>,
        binder_style: BinderStyle,
        binder_type: ExprPtr<'t>,
        level: u16,
    ) -> ExprPtr<'t> {
        let id = FVarId::DbjLevel(level);
        let has_univ_params = self.has_univ_params(binder_type);
        self.alloc_expr(Expr::Local { binder_name, binder_style, binder_type, id, has_univ_params })
    }

    /// Construct a free variable with a unique ID, incrementing the monotonic counter
    /// for unique free variable identifiers.
    pub fn mk_unique(
        &mut self,
        binder_name: NamePtr<'t>,
        binder_style: BinderStyle,
        binder_type: ExprPtr<'t>,
    ) -> ExprPtr<'t> {
        let unique_id = self.unique_counter;
        self.unique_counter += 1;
        let id = FVarId::Unique(unique_id);
        let has_univ_params = self.has_univ_params(binder_type);
        self.alloc_expr(Expr::Local { binder_name, binder_style, binder_type, id, has_univ_params })
    }

    /// "replace" a free variable when closing a binder, decrementing the deBruijn level
    /// counter, so that level can be reused as appropriate.
    pub(crate) fn replace_dbj_level(&mut self, e: ExprPtr<'t>) {
        match self.read_expr(e) {
            Expr::Local { id: FVarId::DbjLevel(level), .. } | Expr::LetLocal { level, .. } => {
                debug_assert_eq!(level + 1, self.dbj_level_counter);
                self.dbj_level_counter -= 1;
            }
            _ => panic!("replace_dbj_level didn't get a Local, got {:?}", self.debug_print(e)),
        }
    }

    /// Convert the deBruijn level of a free variable to a deBruijn index for a bound
    /// variable. This is the same thing as asking "if this element is the `nth` element
    /// when counting from the front of a sequence of length `m`, what is its position
    /// when counting from the back?"
    pub(crate) fn fvar_to_bvar(&mut self, num_open_binders: u16, dbj_level: u16) -> ExprPtr<'t> {
        self.mk_var((num_open_binders - dbj_level) - 1)
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct DagCapacities {
    pub names: usize,
    pub levels: usize,
    pub exprs: usize,
    pub strings: usize,
    pub string_bytes: usize,
    pub bignums: usize,
    pub declars: usize,
}

#[derive(Debug)]
pub struct LeanDag<'a> {
    pub names: UniqueIndexSet<Name<'a>>,
    pub levels: UniqueIndexSet<Level<'a>>,
    pub exprs: UniqueIndexSet<Expr<'a>>,
    pub uparams: FxIndexSet<Arc<[LevelPtr<'a>]>>,
    pub strings: StringInternSet,
    pub bignums: Option<FxIndexSet<BigUint>>,
}

impl<'a> LeanDag<'a> {
    pub fn new(config: &Config) -> Self {
        Self::with_capacities(config, DagCapacities::default())
    }

    pub(crate) fn with_capacities(config: &Config, caps: DagCapacities) -> Self {
        let mut out = Self {
            names: UniqueIndexSet::with_capacity_and_hasher(caps.names),
            levels: UniqueIndexSet::with_capacity_and_hasher(caps.levels),
            exprs: UniqueIndexSet::with_capacity_and_hasher(caps.exprs),
            uparams: FxIndexSet::with_hasher(),
            strings: StringInternSet::with_capacity(caps.strings, caps.string_bytes),
            bignums: if config.nat_extension {
                Some(FxIndexSet::with_capacity_and_hasher(caps.bignums))
            } else {
                None
            },
        };

        let _ = out.names.insert(Name::Anon);
        let _ = out.levels.insert(Level::Zero);
        out
    }

    pub(crate) fn reset(&mut self) {
        self.names.reset(1);
        self.levels.reset(1);
        self.exprs.reset(0);
        self.uparams.reset(0);
        self.strings.reset();
        if let Some(b) = self.bignums.as_mut() {
            b.reset(0);
        }
    }

    /// Used for constructing the name cache;
    pub(crate) fn anonymous(&self) -> NamePtr<'a> {
        debug_assert_eq!(self.names.get_index(0).copied().unwrap(), Name::Anon);
        Ptr::from(DagMarker::ExportFile, 0)
    }

    /// Used for constructing the name cache;
    pub(crate) fn zero(&self) -> LevelPtr<'a> {
        debug_assert_eq!(self.levels.get_index(0).copied().unwrap(), Level::Zero);
        Ptr::from(DagMarker::ExportFile, 0)
    }

    /// Used for constructing the name cache;
    fn get_string_ptr(&self, s: &str) -> Option<StringPtr<'a>> {
        self.strings.get_index_of(s).map(|idx| Ptr::from(DagMarker::ExportFile, idx))
    }

    // Find e.g. `Quot.lift` from "Quot.lift"
    fn find_name(&self, dot_separated_name: &str) -> Option<NamePtr<'a>> {
        let mut pfx = self.anonymous();
        for s in dot_separated_name.split('.') {
            if let Ok(num) = s.parse::<u64>() {
                let hash = hash64!(crate::name::NUM_HASH, pfx, num);
                if let Some(idx) = self.names.get_index_of(&Name::Num(pfx, num, hash)) {
                    pfx = Ptr::from(DagMarker::ExportFile, idx);
                    continue
                }
            } else if let Some(sfx) = self.get_string_ptr(s) {
                let hash = hash64!(crate::name::STR_HASH, pfx, sfx);
                if let Some(idx) = self.names.get_index_of(&Name::Str(pfx, sfx, hash)) {
                    pfx = Ptr::from(DagMarker::ExportFile, idx);
                    continue
                }
            }
            return None
        }
        Some(pfx)
    }

    /// If these names are present in the export file, we want to cache
    /// them since we need to retrieve them quite frequently.
    pub(crate) fn mk_name_cache(&self) -> NameCache<'a> {
        NameCache {
            eager_reduce: self.find_name("eagerReduce"),
            quot: self.find_name("Quot"),
            quot_mk: self.find_name("Quot.mk"),
            quot_lift: self.find_name("Quot.lift"),
            quot_ind: self.find_name("Quot.ind"),
            string: self.find_name("String"),
            string_of_list: self.find_name("String.ofList"),
            nat: self.find_name("Nat"),
            nat_zero: self.find_name("Nat.zero"),
            nat_succ: self.find_name("Nat.succ"),
            nat_add: self.find_name("Nat.add"),
            nat_sub: self.find_name("Nat.sub"),
            nat_mul: self.find_name("Nat.mul"),
            nat_pow: self.find_name("Nat.pow"),
            nat_mod: self.find_name("Nat.mod"),
            nat_div: self.find_name("Nat.div"),
            nat_beq: self.find_name("Nat.beq"),
            nat_ble: self.find_name("Nat.ble"),
            nat_gcd: self.find_name("Nat.gcd"),
            nat_xor: self.find_name("Nat.xor"),
            nat_land: self.find_name("Nat.land"),
            nat_lor: self.find_name("Nat.lor"),
            nat_shl: self.find_name("Nat.shiftLeft"),
            nat_shr: self.find_name("Nat.shiftRight"),
            bool_true: self.find_name("Bool.true"),
            bool_false: self.find_name("Bool.false"),
            char: self.find_name("Char"),
            char_of_nat: self.find_name("Char.ofNat"),
            list: self.find_name("List"),
            list_nil: self.find_name("List.nil"),
            list_cons: self.find_name("List.cons"),
        }
    }

    /// Look up hot nullary kernel `Const` expressions already present in `self.exprs` so the type
    /// checker can read them in `O(1)` without hashing or probing `LeanDag`.
    pub(crate) fn mk_const_cache(&self, nc: &NameCache<'a>) -> ConstCache<'a> {
        let empty_slice: &[LevelPtr<'a>] = &[];
        let empty_levels = self
            .uparams
            .get_index_of(empty_slice)
            .map(|idx| Ptr::from(DagMarker::ExportFile, idx));
        let find_const0 = |opt_name: Option<NamePtr<'a>>| -> Option<ExprPtr<'a>> {
            let name = opt_name?;
            let levels = empty_levels?;
            let e = Expr::Const {
                name,
                levels,
                has_univ_params: false,
            };
            self.exprs
                .get_index_of(&e)
                .map(|idx| Ptr::from(DagMarker::ExportFile, idx))
        };
        ConstCache {
            empty_levels,
            c_bool_true: find_const0(nc.bool_true),
            c_bool_false: find_const0(nc.bool_false),
            c_nat_zero: find_const0(nc.nat_zero),
            c_nat_succ: find_const0(nc.nat_succ),
            nat_type: find_const0(nc.nat),
            string_type: find_const0(nc.string),
        }
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct ConstCache<'p> {
    pub(crate) empty_levels: Option<LevelsPtr<'p>>,
    pub(crate) c_bool_true: Option<ExprPtr<'p>>,
    pub(crate) c_bool_false: Option<ExprPtr<'p>>,
    pub(crate) c_nat_zero: Option<ExprPtr<'p>>,
    pub(crate) c_nat_succ: Option<ExprPtr<'p>>,
    pub(crate) nat_type: Option<ExprPtr<'p>>,
    pub(crate) string_type: Option<ExprPtr<'p>>,
}

/// This just caches common names; the values are `Some(x)` if the name
/// is present in the export file, otherwise they're `None`.
#[derive(Debug, Clone, Copy)]
pub struct NameCache<'p> {
    pub(crate) eager_reduce: Option<NamePtr<'p>>,
    pub(crate) quot: Option<NamePtr<'p>>,
    pub(crate) quot_mk: Option<NamePtr<'p>>,
    pub(crate) quot_lift: Option<NamePtr<'p>>,
    pub(crate) quot_ind: Option<NamePtr<'p>>,
    pub(crate) nat: Option<NamePtr<'p>>,
    pub(crate) nat_zero: Option<NamePtr<'p>>,
    pub(crate) nat_succ: Option<NamePtr<'p>>,
    pub(crate) nat_add: Option<NamePtr<'p>>,
    pub(crate) nat_sub: Option<NamePtr<'p>>,
    pub(crate) nat_mul: Option<NamePtr<'p>>,
    pub(crate) nat_pow: Option<NamePtr<'p>>,
    pub(crate) nat_mod: Option<NamePtr<'p>>,
    pub(crate) nat_div: Option<NamePtr<'p>>,
    pub(crate) nat_beq: Option<NamePtr<'p>>,
    pub(crate) nat_ble: Option<NamePtr<'p>>,
    pub(crate) nat_gcd: Option<NamePtr<'p>>,
    pub(crate) nat_xor: Option<NamePtr<'p>>,
    pub(crate) nat_land: Option<NamePtr<'p>>,
    pub(crate) nat_lor: Option<NamePtr<'p>>,
    pub(crate) nat_shr: Option<NamePtr<'p>>,
    pub(crate) nat_shl: Option<NamePtr<'p>>,
    pub(crate) string: Option<NamePtr<'p>>,
    pub(crate) string_of_list: Option<NamePtr<'p>>,
    pub(crate) bool_false: Option<NamePtr<'p>>,
    pub(crate) bool_true: Option<NamePtr<'p>>,
    pub(crate) char: Option<NamePtr<'p>>,
    pub(crate) char_of_nat: Option<NamePtr<'p>>,
    #[allow(dead_code)]
    pub(crate) list: Option<NamePtr<'p>>,
    pub(crate) list_nil: Option<NamePtr<'p>>,
    pub(crate) list_cons: Option<NamePtr<'p>>,
}

/// Unordered pair of `ExprPtr`s packed into a single `u64` for fast `UniqueHashSet` hashing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SortedPair<'t>(u64, PhantomData<&'t ()>);

impl<'t> SortedPair<'t> {
    #[inline]
    pub fn new(a: ExprPtr<'t>, b: ExprPtr<'t>) -> Self {
        let packed = if a.raw() <= b.raw() {
            pack_expr_pair(a, b)
        } else {
            pack_expr_pair(b, a)
        };
        Self(packed, PhantomData)
    }
}

impl std::hash::Hash for SortedPair<'_> {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.0);
    }
}

pub(crate) struct TcCache<'t> {
    pub(crate) infer_cache_check: UniqueHashMap<ExprPtr<'t>, ExprPtr<'t>>,
    pub(crate) infer_cache_no_check: UniqueHashMap<ExprPtr<'t>, ExprPtr<'t>>,
    pub(crate) whnf_cache: UniqueHashMap<ExprPtr<'t>, ExprPtr<'t>>,
    pub(crate) whnf_no_unfolding_cache: UniqueHashMap<ExprPtr<'t>, ExprPtr<'t>>,
    pub(crate) eq_cache: UniqueHashSet<SortedPair<'t>>,
    /// A cache of congruence failures during the lazy delta step procedure.
    pub(crate) congr_fail_cache: UniqueHashSet<SortedPair<'t>>,
    /// Per-declaration memos of `def_eq` calls that returned `false`, split by `eager_mode` so
    /// each entry packs `(x, y)` into 8 bytes instead of `(ExprPtr, ExprPtr, bool)` (12 bytes).
    pub(crate) defeq_fail_cache: UniqueHashSet<u64>,
    pub(crate) defeq_fail_eager_cache: UniqueHashSet<u64>,
    /// Strong reduction is not used during type-checking, this is more of a library/inspection feature.
    pub(crate) strong_cache: UniqueHashMap<(ExprPtr<'t>, bool, bool), ExprPtr<'t>>,
}

impl<'t> TcCache<'t> {
    pub(crate) fn new() -> Self {
        Self {
            infer_cache_check: new_unique_hash_map(),
            infer_cache_no_check: new_unique_hash_map(),
            whnf_cache: new_unique_hash_map(),
            whnf_no_unfolding_cache: new_unique_hash_map(),
            eq_cache: new_unique_hash_set(),
            congr_fail_cache: new_unique_hash_set(),
            defeq_fail_cache: new_unique_hash_set(),
            defeq_fail_eager_cache: new_unique_hash_set(),
            strong_cache: new_unique_hash_map(),
        }
    }

    pub(crate) fn clear(&mut self) {
        self.infer_cache_check.clear();
        self.infer_cache_no_check.clear();
        self.whnf_cache.clear();
        self.whnf_no_unfolding_cache.clear();
        self.eq_cache.clear();
        self.congr_fail_cache.clear();
        self.defeq_fail_cache.clear();
        self.defeq_fail_eager_cache.clear();
        self.strong_cache.clear();
    }

    pub(crate) fn reset(&mut self) {
        reset_unique_map(&mut self.infer_cache_check);
        reset_unique_map(&mut self.infer_cache_no_check);
        reset_unique_map(&mut self.whnf_cache);
        reset_unique_map(&mut self.whnf_no_unfolding_cache);
        reset_unique_set(&mut self.eq_cache);
        reset_unique_set(&mut self.congr_fail_cache);
        reset_unique_set(&mut self.defeq_fail_cache);
        reset_unique_set(&mut self.defeq_fail_eager_cache);
        reset_unique_map(&mut self.strong_cache);
    }
}

#[derive(Debug, Clone, Deserialize)]
pub struct Config {
    /// The path to the export file to be checked (if `none`, users must specify `use_stdin: true`)
    pub export_file_path: Option<PathBuf>,

    /// A value indicating whether the type checker should look to stdin to receive the export file.
    #[serde(default)]
    pub use_stdin: bool,

    /// A list of the whitelisted axioms the user wants to allow.
    pub permitted_axioms: Option<Vec<String>>,

    /// A boolean indicating what behavior the typechecker should exhibit when encountering
    /// an axiom in an export file which has not explicitly been named in `permitted_axioms`.
    /// if `unpermitted_axiom_hard_error: true`, the typechecker will fail with a hard error.
    /// if `unpermitted_axiom_hard_error: false`, the typechecker will NOT add the axiom to the environment,
    /// and will continue typechecking in an environment that does not contain the disallowed axiom.
    #[serde(default = "default_true")]
    pub unpermitted_axiom_hard_error: bool,

    /// Number of worker threads to use for type checking. Values of 0 or 1 use one worker.
    #[serde(default)]
    pub num_threads: usize,

    /// Stack size in bytes for each checking worker, including serial checking.
    /// Must be positive. Defaults to 32 MiB.
    #[serde(default = "default_stack_size_bytes")]
    pub stack_size_bytes: usize,

    #[serde(default)] 
    pub nat_extension: bool,
    #[serde(default)] 
    pub string_extension: bool,

    /// A list of declaration names the user wants to be pretty-printed back to them on termination.
    pub pp_declars: Option<Vec<String>>,

    /// Indicates what the typechecker should do when it's been asked to pretty-print a declaration
    /// that is not actually in the environment. We give this option because that scenario is 
    /// strongly indicative of a mismatch between what the user thinks is in the export file and
    /// what is actually in the export file.
    /// If `true`, the typechecker will fail with a hard error. 
    /// If `false`, the typechecker will not fail just because of this.
    #[serde(default = "default_true")]
    pub unknown_pp_declar_hard_error: bool,

    #[serde(default)]
    pub pp_options: PpOptions,

    /// Optionally, a path to write the pretty-printer output to.
    pub pp_output_path: Option<PathBuf>,

    #[serde(default)]
    pub pp_to_stdout: bool,

    #[serde(default)]
    pub print_success_message: bool,

    /// If `true`, the typechecker will print the axioms actually admitted to the environment
    /// when typechecking is finished. 
    #[serde(default = "default_true")]
    pub print_axioms: bool,

    /// If set to `true`, will allow all axioms to be admitted to the environment. 
    /// This is checked so as to be mutually exclusive with any of the axiom allow list/whitelist features.
    #[serde(default)]
    pub unsafe_permit_all_axioms: bool,
}

impl TryFrom<&Path> for Config {
    type Error = Box<dyn Error>;
    fn try_from(p: &Path) -> Result<Config, Self::Error> {
        match OpenOptions::new().read(true).truncate(false).open(p) {
            Err(e) => Err(Box::from(format!("failed to open configuration file: {:?}", e))),
            Ok(config_file) => {
                let config = serde_json::from_reader::<_, Config>(BufReader::new(config_file))?;
                if config.export_file_path.is_none() && !config.use_stdin {
                    return Err(Box::from(format!("incompatible config options: must specify a path to an export file OR set `use_stdin: true`")))
                }
                if config.export_file_path.is_some() && config.use_stdin {
                    return Err(Box::from(format!("incompatible config options: if an export file path is given, `use_stdin` cannot be `true`")))
                }
                if config.unsafe_permit_all_axioms {
                    if config.unpermitted_axiom_hard_error {
                        return Err(Box::from(format!("incompatible config options: unsafe_permit_all_axioms && unpermitted_axioms_hard_error")))
                    }
                    if config.permitted_axioms.is_some() {
                        return Err(Box::from(format!("incompatible config options: unsafe_permit_all_axioms && nonempty permitted_axioms list")))
                    }
                }
                Ok(config)
            }
        }
    }
}

pub enum PpDestination {
    File(BufWriter<std::fs::File>),
    Stdout(BufWriter<std::io::Stdout>),
}

impl PpDestination {
    pub(crate) fn stdout() -> Self { Self::Stdout(BufWriter::new(std::io::stdout())) }
    pub(crate) fn write_line(&mut self, s: String, sep: &str) -> Result<usize, Box<dyn Error>> {
        match self {
            PpDestination::File(f) => f.write(s.as_bytes()).and_then(|_| f.write(sep.as_bytes())).map_err(Box::from),
            PpDestination::Stdout(f) => f.write(s.as_bytes()).and_then(|_| f.write(sep.as_bytes())).map_err(Box::from),
        }
    }
}

impl Config {
    pub fn get_pp_destination(&self) -> Result<Option<PpDestination>, Box<dyn Error>> {
        if let Some(pathbuf) = self.pp_output_path.as_ref() {
            match OpenOptions::new().write(true).truncate(false).open(pathbuf) {
                Ok(file) => Ok(Some(PpDestination::File(BufWriter::new(file)))),
                Err(e) => Err(Box::from(format!("Failed to open pretty printer destination file: {:?}", e))),
            }
        } else if self.pp_to_stdout {
            Ok(Some(PpDestination::stdout()))
        } else {
            Ok(None)
        }
    }

    // Returns the export file, and a list of strings representing the names of "skipped" axioms
    // (axioms which were in the export file, but not allowed by the execution config).
    pub fn to_export_file<'a>(self) -> Result<(ExportFile<'a>, Vec<String>), Box<dyn Error>> {
        if let Some(pathbuf) = self.export_file_path.as_ref() {
            match OpenOptions::new().read(true).truncate(false).open(pathbuf) {
                Ok(file) => crate::parser::parse_export_file(BufReader::new(file), self),
                Err(e) => Err(Box::from(format!("Failed to open export file: {:?}", e))),
            }
        } else if self.use_stdin {
            let reader = BufReader::new(std::io::stdin());
            crate::parser::parse_export_file(reader, self)
        } else {
            panic!("Configuration file must specify en export file path or \"use_stdin\": true")
        }
    }
}

// The intent is to use this for reporting exit status/error info
// when we go back and get rid of all of the `panic!` invocations
// and use more involved error handling.
#[allow(dead_code)]
#[derive(Debug, Clone)]
struct ExitStatus {
    tc_err: Option<String>,
    pp_err: Option<String>
}

