//! Merkle tree over the public environment, sorted by canonical name key.
//!
//! The root commits to the leaf count, so a proof can show two leaves are adjacent (or first /
//! last), which is what non-membership needs.

use serde::{Deserialize, Serialize};

use crate::{sha256, Digest32, Error};

const ZERO: Digest32 = [0u8; 32];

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
    sha256(&[
        &[0u8],
        &(key.len() as u64).to_le_bytes(),
        key,
        digest,
        &[axioms_ok as u8],
    ])
}

fn inner(l: &Digest32, r: &Digest32) -> Digest32 {
    sha256(&[&[1u8], l, r])
}

fn root_of(n: u64, top: &Digest32) -> Digest32 {
    sha256(&[b"pico-lean/env-root/v1\0", &n.to_le_bytes(), top])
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

pub(crate) fn verify_non_membership_raw(
    root: &Digest32,
    leaf_count: u64,
    key: &[u8],
    left: Option<RawNeighbor<'_>>,
    right: Option<RawNeighbor<'_>>,
) -> bool {
    let ok = |n: &RawNeighbor<'_>| {
        verify_membership_raw(
            root,
            leaf_count,
            n.key,
            n.digest,
            n.axioms_ok,
            n.index,
            n.siblings_count,
            n.siblings_bytes,
        )
    };
    match (&left, &right) {
        (None, None) => leaf_count == 0 && root_of(0, &ZERO) == *root,
        (Some(l), None) => ok(l) && l.index + 1 == leaf_count && l.key < key,
        (None, Some(r)) => ok(r) && r.index == 0 && key < r.key,
        (Some(l), Some(r)) => {
            ok(l) && ok(r) && l.index + 1 == r.index && l.key < key && key < r.key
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
