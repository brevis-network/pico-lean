//! Merkle tree over the public environment, sorted by canonical name key.
//!
//! The root commits to the leaf count, so a proof can show two leaves are adjacent (or first /
//! last), which is what non-membership needs.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::{sha256, Digest32, Error};

const ZERO: Digest32 = [0u8; 32];
const DOMAIN_ROOT: &[u8; 22] = b"pico-lean/env-root/v1\0";

/// One name in the public-environment tree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnvLeaf {
    /// Dotted name, for display only. Not injective; never used as a key.
    pub name: String,
    /// Structured name key: the sort key and the key of witness entries.
    pub key: Vec<u8>,
    /// Digest of the unit this name belongs to (the whole inductive block for its members).
    pub digest: Digest32,
    /// The unit's transitive axiom closure, proofs included, is inside the whitelist.
    pub axioms_ok: bool,
}

fn leaf_node(key: &[u8], digest: &Digest32, axioms_ok: bool) -> Digest32 {
    if key.len() <= 86 {
        let mut buf = [0u8; 128];
        buf[0] = 0;
        buf[1..9].copy_from_slice(&(key.len() as u64).to_le_bytes());
        let key_end = 9 + key.len();
        buf[9..key_end].copy_from_slice(key);
        buf[key_end..key_end + 32].copy_from_slice(digest);
        buf[key_end + 32] = axioms_ok as u8;
        return Sha256::digest(&buf[..key_end + 33]).into();
    }
    sha256(&[
        &[0u8],
        &(key.len() as u64).to_le_bytes(),
        key,
        digest,
        &[axioms_ok as u8],
    ])
}

#[inline]
fn inner(l: &Digest32, r: &Digest32) -> Digest32 {
    let mut buf = [0u8; 65];
    buf[0] = 1;
    buf[1..33].copy_from_slice(l);
    buf[33..65].copy_from_slice(r);
    Sha256::digest(buf).into()
}

#[inline]
fn root_of(n: u64, top: &Digest32) -> Digest32 {
    let mut buf = [0u8; 62];
    buf[..22].copy_from_slice(DOMAIN_ROOT);
    buf[22..30].copy_from_slice(&n.to_le_bytes());
    buf[30..62].copy_from_slice(top);
    Sha256::digest(buf).into()
}

/// Largest leaf count a proof may claim; far above any Lean environment, and keeps `depth` small.
pub const MAX_LEAVES: u64 = 1 << 40;

/// Path length for `n` leaves: the least `d` with `2^d >= n`.
fn depth(n: u64) -> usize {
    if n <= 1 {
        0
    } else {
        (64 - (n - 1).leading_zeros()) as usize
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MembershipProof {
    pub index: u64,
    pub siblings: Vec<Digest32>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NeighborProof {
    pub key: Vec<u8>,
    pub digest: Digest32,
    pub axioms_ok: bool,
    pub proof: MembershipProof,
}

/// The leaves just below and just above the missing key (either is absent at an end).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NonMembershipProof {
    pub left: Option<NeighborProof>,
    pub right: Option<NeighborProof>,
}

/// Recompute the root from one leaf. Checks the path length against the leaf count.
pub fn verify_membership(
    root: &Digest32,
    leaf_count: u64,
    key: &[u8],
    digest: &Digest32,
    axioms_ok: bool,
    p: &MembershipProof,
) -> bool {
    if leaf_count > MAX_LEAVES || p.index >= leaf_count || p.siblings.len() != depth(leaf_count) {
        return false;
    }
    let mut h = leaf_node(key, digest, axioms_ok);
    let mut idx = p.index;
    for s in &p.siblings {
        h = if idx & 1 == 0 {
            inner(&h, s)
        } else {
            inner(s, &h)
        };
        idx >>= 1;
    }
    root_of(leaf_count, &h) == *root
}

/// Zero-copy membership verification over a packed 32-byte-aligned `siblings_bytes` slice.
// The public-unit path passes a proof's fields straight from the witness reader.
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_membership_raw(
    root: &Digest32,
    leaf_count: u64,
    key: &[u8],
    digest: &Digest32,
    axioms_ok: bool,
    index: u64,
    siblings_count: usize,
    siblings_bytes: &[u8],
) -> bool {
    debug_assert_eq!(siblings_bytes.len(), siblings_count * 32);
    if leaf_count > MAX_LEAVES || index >= leaf_count || siblings_count != depth(leaf_count) {
        return false;
    }
    let mut h = leaf_node(key, digest, axioms_ok);
    let mut idx = index;
    for s in siblings_bytes.as_chunks::<32>().0 {
        h = if idx & 1 == 0 {
            inner(&h, s)
        } else {
            inner(s, &h)
        };
        idx >>= 1;
    }
    root_of(leaf_count, &h) == *root
}

#[derive(Clone, Copy)]
pub(crate) struct RawNeighbor<'a> {
    pub key: &'a [u8],
    pub digest: &'a Digest32,
    pub axioms_ok: bool,
    pub index: u64,
    pub siblings_count: usize,
    pub siblings_bytes: &'a [u8],
}

/// Small fixed-slot cache of raw witness neighbor byte slices already verified against a single
/// `(root, leaf_count)` pair. Because the raw slice uniquely determines every input to
/// [`verify_membership_raw`], consecutive private declarations in the same namespace reuse the
/// proven Merkle path in O(1) without re-running SHA-256 precompiles.
pub(crate) struct NeighborCache<'a> {
    slots: [&'a [u8]; 4],
    next: usize,
}

impl<'a> NeighborCache<'a> {
    pub(crate) fn new() -> Self {
        Self {
            slots: [&[]; 4],
            next: 0,
        }
    }

    #[inline]
    fn contains(&self, raw: &[u8]) -> bool {
        !raw.is_empty() && self.slots.iter().any(|&s| s == raw)
    }

    #[inline]
    fn insert(&mut self, raw: &'a [u8]) {
        if !raw.is_empty() {
            self.slots[self.next] = raw;
            self.next = (self.next + 1) & 3;
        }
    }
}

pub(crate) fn verify_non_membership_raw_cached<'a>(
    root: &Digest32,
    leaf_count: u64,
    key: &[u8],
    left: Option<(RawNeighbor<'a>, &'a [u8])>,
    right: Option<(RawNeighbor<'a>, &'a [u8])>,
    cache: &mut NeighborCache<'a>,
) -> bool {
    let verify_one = |n: &RawNeighbor<'a>, raw: &'a [u8], cache: &mut NeighborCache<'a>| -> bool {
        if cache.contains(raw) {
            return true;
        }
        let ok = verify_membership_raw(
            root,
            leaf_count,
            n.key,
            n.digest,
            n.axioms_ok,
            n.index,
            n.siblings_count,
            n.siblings_bytes,
        );
        if ok {
            cache.insert(raw);
        }
        ok
    };
    match (left, right) {
        (None, None) => leaf_count == 0 && root_of(0, &ZERO) == *root,
        (Some((l, lr)), None) => {
            l.index + 1 == leaf_count && l.key < key && verify_one(&l, lr, cache)
        }
        (None, Some((r, rr))) => r.index == 0 && key < r.key && verify_one(&r, rr, cache),
        (Some((l, lr)), Some((r, rr))) => {
            l.index + 1 == r.index
                && l.key < key
                && key < r.key
                && verify_one(&l, lr, cache)
                && verify_one(&r, rr, cache)
        }
    }
}

pub fn verify_non_membership(
    root: &Digest32,
    leaf_count: u64,
    key: &[u8],
    p: &NonMembershipProof,
) -> bool {
    let ok = |n: &NeighborProof| {
        verify_membership(root, leaf_count, &n.key, &n.digest, n.axioms_ok, &n.proof)
    };
    match (&p.left, &p.right) {
        // An empty tree: the root itself must be the empty root, or any non-empty tree could be
        // passed off as empty.
        (None, None) => leaf_count == 0 && root_of(0, &ZERO) == *root,
        (Some(l), None) => ok(l) && l.proof.index + 1 == leaf_count && l.key.as_slice() < key,
        (None, Some(r)) => ok(r) && r.proof.index == 0 && key < r.key.as_slice(),
        (Some(l), Some(r)) => {
            ok(l)
                && ok(r)
                && l.proof.index + 1 == r.proof.index
                && l.key.as_slice() < key
                && key < r.key.as_slice()
        }
    }
}

/// The tree over sorted, unique leaves.
pub struct PublicEnvTree {
    leaves: Vec<EnvLeaf>,
    /// levels[0] = leaf nodes padded to a power of two; last level = [top].
    levels: Vec<Vec<Digest32>>,
}

impl PublicEnvTree {
    #[cfg(not(feature = "host"))]
    pub fn new(mut leaves: Vec<EnvLeaf>) -> Result<Self, Error> {
        leaves.sort_by(|a, b| a.key.cmp(&b.key));
        for w in leaves.windows(2) {
            if w[0].key == w[1].key {
                return Err(Error::Encoding(format!(
                    "duplicate public name {}",
                    w[0].name
                )));
            }
        }
        let n = leaves.len() as u64;
        let mut level: Vec<Digest32> = leaves
            .iter()
            .map(|l| leaf_node(&l.key, &l.digest, l.axioms_ok))
            .collect();
        level.resize(1usize << depth(n), ZERO);
        let mut levels = vec![level];
        while levels.last().unwrap().len() > 1 {
            let prev = levels.last().unwrap();
            levels.push(prev.chunks(2).map(|c| inner(&c[0], &c[1])).collect());
        }
        Ok(Self { leaves, levels })
    }

    #[cfg(feature = "host")]
    pub fn new(mut leaves: Vec<EnvLeaf>) -> Result<Self, Error> {
        if !leaves.windows(2).all(|w| w[0].key <= w[1].key) {
            leaves.sort_by(|a, b| a.key.cmp(&b.key));
        }
        for w in leaves.windows(2) {
            if w[0].key == w[1].key {
                return Err(Error::Encoding(format!(
                    "duplicate public name {}",
                    w[0].name
                )));
            }
        }
        let n = leaves.len() as u64;
        let padded = 1usize << depth(n);
        let mut level = Vec::with_capacity(padded);
        for part in crate::par_chunks(&leaves, 2048, 1, |_, chunk| {
            chunk
                .iter()
                .map(|l| leaf_node(&l.key, &l.digest, l.axioms_ok))
                .collect::<Vec<_>>()
        }) {
            level.extend(part);
        }
        level.resize(padded, ZERO);
        let mut levels = vec![level];
        while levels.last().unwrap().len() > 1 {
            let prev = levels.last().unwrap();
            let mut next = Vec::with_capacity(prev.len() / 2);
            for part in crate::par_chunks(prev, 4096, 2, |_, chunk| {
                chunk
                    .chunks(2)
                    .map(|c| inner(&c[0], &c[1]))
                    .collect::<Vec<_>>()
            }) {
                next.extend(part);
            }
            levels.push(next);
        }
        Ok(Self { leaves, levels })
    }

    /// Compute the Merkle root directly over `leaves` when already strictly sorted, without
    /// cloning `leaves` or retaining internal levels. Returns `Ok(None)` if `leaves` is not sorted.
    #[cfg(feature = "host")]
    pub fn compute_root_if_sorted(leaves: &[EnvLeaf]) -> Result<Option<Digest32>, Error> {
        for w in leaves.windows(2) {
            match w[0].key.cmp(&w[1].key) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => {
                    return Err(Error::Encoding(format!(
                        "duplicate public name {}",
                        w[0].name
                    )));
                }
                std::cmp::Ordering::Greater => return Ok(None),
            }
        }
        if leaves.is_empty() {
            return Ok(Some(root_of(0, &ZERO)));
        }
        let n = leaves.len() as u64;
        let padded = 1usize << depth(n);
        let mut cur = Vec::with_capacity(padded);
        for part in crate::par_chunks(leaves, 2048, 1, |_, chunk| {
            chunk
                .iter()
                .map(|l| leaf_node(&l.key, &l.digest, l.axioms_ok))
                .collect::<Vec<_>>()
        }) {
            cur.extend(part);
        }
        cur.resize(padded, ZERO);
        while cur.len() > 1 {
            let mut next = Vec::with_capacity(cur.len() / 2);
            for part in crate::par_chunks(&cur, 4096, 2, |_, chunk| {
                chunk
                    .chunks(2)
                    .map(|c| inner(&c[0], &c[1]))
                    .collect::<Vec<_>>()
            }) {
                next.extend(part);
            }
            cur = next;
        }
        Ok(Some(root_of(n, &cur[0])))
    }

    #[cfg(feature = "host")]
    pub fn into_leaves(self) -> Vec<EnvLeaf> {
        self.leaves
    }

    pub fn len(&self) -> u64 {
        self.leaves.len() as u64
    }

    pub fn is_empty(&self) -> bool {
        self.leaves.is_empty()
    }

    pub fn leaves(&self) -> &[EnvLeaf] {
        &self.leaves
    }

    pub fn root(&self) -> Digest32 {
        let top = if self.leaves.is_empty() {
            ZERO
        } else {
            self.levels.last().unwrap()[0]
        };
        root_of(self.len(), &top)
    }

    fn path(&self, index: usize) -> MembershipProof {
        let mut siblings = Vec::new();
        let mut i = index;
        for level in &self.levels[..self.levels.len() - 1] {
            siblings.push(level[i ^ 1]);
            i >>= 1;
        }
        MembershipProof {
            index: index as u64,
            siblings,
        }
    }

    pub fn find(&self, key: &[u8]) -> Result<usize, usize> {
        self.leaves.binary_search_by(|l| l.key.as_slice().cmp(key))
    }

    pub fn get(&self, key: &[u8]) -> Option<&EnvLeaf> {
        self.find(key).ok().map(|i| &self.leaves[i])
    }

    pub fn membership(&self, key: &[u8]) -> Option<MembershipProof> {
        self.find(key).ok().map(|i| self.path(i))
    }

    pub fn non_membership(&self, key: &[u8]) -> Option<NonMembershipProof> {
        let pos = self.find(key).err()?;
        let neighbor = |i: usize| NeighborProof {
            key: self.leaves[i].key.clone(),
            digest: self.leaves[i].digest,
            axioms_ok: self.leaves[i].axioms_ok,
            proof: self.path(i),
        };
        Some(NonMembershipProof {
            left: pos.checked_sub(1).map(neighbor),
            right: (pos < self.leaves.len()).then(|| neighbor(pos)),
        })
    }
}
