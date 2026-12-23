//! Salted compacted 256-bit Sparse Merkle Tree (SMT) for chaining verified private declarations
//! across proof segments (`priv_root_in -> priv_root_out`).
//!
//! Each private declaration's canonical structured name key `raw_key` is mapped under a secret
//! 32-byte `chain_salt` (bound publicly via `chain_commitment(chain_salt)`) to a 256-bit trie key:
//! `pkey = SHA256("pico-lean/priv-key/v1\0" || chain_salt || raw_key)`.
//!
//! Canonical subtree hash at depth `d in 0..=256`:
//! - Empty subtree (0 keys): `EMPTY_PRIV_ROOT` (`[0u8; 32]`).
//! - Singleton subtree (1 key `(pkey, unit_digest)`):
//!   `SHA256("pico-lean/priv-smt-leaf/v1\0" || pkey || unit_digest)` (depth-independent).
//! - Branching subtree (>= 2 keys, at depth `d < 256`):
//!   `SHA256("pico-lean/priv-smt-node/v1\0" || [d as u8] || hash(left) || hash(right))`.
//!
//! Because singletons collapse upward and keys are pseudorandom 256-bit digests, the tree hash is
//! order-independent, hides the declaration names and exact count, prevents duplicate private
//! declarations across segments, and uses `O(log N)` (~16) hashes per membership or insertion proof.

use serde::{Deserialize, Serialize};

use crate::{sha256, Digest32, Error};

/// Canonical root of an empty private environment (required as `priv_root_in` of segment 0).
pub const EMPTY_PRIV_ROOT: Digest32 = [0u8; 32];

const DOMAIN_CHAIN_COMMIT: &[u8] = b"pico-lean/chain-salt/v1\0";
const DOMAIN_PRIV_KEY: &[u8] = b"pico-lean/priv-key/v1\0";
const DOMAIN_PRIV_SMT_LEAF: &[u8] = b"pico-lean/priv-smt-leaf/v1\0";
const DOMAIN_PRIV_SMT_NODE: &[u8] = b"pico-lean/priv-smt-node/v1\0";

/// Public commitment to a chain's 32-byte random `chain_salt`, shared across all segments of one
/// segmented proof so no two segments can use different salts.
pub fn chain_commitment(chain_salt: &Digest32) -> Digest32 {
    sha256(&[DOMAIN_CHAIN_COMMIT, chain_salt])
}

/// Salted 256-bit trie key for a private declaration's structured name key.
pub fn priv_key(chain_salt: &Digest32, raw_name_key: &[u8]) -> Digest32 {
    sha256(&[DOMAIN_PRIV_KEY, chain_salt, raw_name_key])
}

/// Canonical hash of a singleton leaf `(pkey, unit_digest)`.
pub fn priv_leaf_hash(pkey: &Digest32, unit_digest: &Digest32) -> Digest32 {
    let h = sha256(&[DOMAIN_PRIV_SMT_LEAF, pkey, unit_digest]);
    assert_ne!(h, EMPTY_PRIV_ROOT, "zero SHA-256 leaf digest");
    h
}

/// Canonical hash of an internal branching node at `depth` (`0..256`).
pub fn priv_node_hash(depth: u8, left: &Digest32, right: &Digest32) -> Digest32 {
    let h = sha256(&[DOMAIN_PRIV_SMT_NODE, &[depth], left, right]);
    assert_ne!(h, EMPTY_PRIV_ROOT, "zero SHA-256 node digest");
    h
}

#[inline]
fn bit_at(k: &Digest32, depth: usize) -> u8 {
    (k[depth >> 3] >> (7 - (depth & 7))) & 1
}

/// Length (`0..=256`) of the shared MSB-first bit prefix of `a` and `b` (`256` iff `a == b`).
fn shared_prefix_len(a: &Digest32, b: &Digest32) -> usize {
    for i in 0..32 {
        let diff = a[i] ^ b[i];
        if diff != 0 {
            return i * 8 + diff.leading_zeros() as usize;
        }
    }
    256
}

/// Proof that `(pkey, unit_digest)` is present in a private environment SMT root.
/// `siblings[d]` holds the sibling subtree hash at depth `d` (`0..siblings.len()`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrivMembershipProof {
    pub siblings: Vec<Digest32>,
}

/// Proof that `pkey` is absent from `old_root`, sufficient to compute the canonical `new_root`
/// after inserting `(pkey, unit_digest)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrivInsertProof {
    /// `None` if the descent along `pkey` hits an empty child at depth `siblings.len()`;
    /// `Some((other_pkey, other_unit_digest))` if it hits a singleton leaf sharing the
    /// `siblings.len()`-bit prefix with `pkey`.
    pub existing_leaf: Option<(Digest32, Digest32)>,
    pub siblings: Vec<Digest32>,
}

/// Verify membership of `(pkey, unit_digest)` in `root` using a decoded proof.
pub fn verify_priv_membership(
    root: &Digest32,
    pkey: &Digest32,
    unit_digest: &Digest32,
    proof: &PrivMembershipProof,
) -> bool {
    let mut flat = Vec::with_capacity(proof.siblings.len() * 32);
    for s in &proof.siblings {
        flat.extend_from_slice(s);
    }
    verify_priv_membership_raw(root, pkey, unit_digest, proof.siblings.len(), &flat)
}

/// Zero-copy membership verification over a packed `32 * siblings_count`-byte slice.
pub fn verify_priv_membership_raw(
    root: &Digest32,
    pkey: &Digest32,
    unit_digest: &Digest32,
    siblings_count: usize,
    siblings_bytes: &[u8],
) -> bool {
    debug_assert_eq!(siblings_bytes.len(), siblings_count * 32);
    if *root == EMPTY_PRIV_ROOT || siblings_count > 256 {
        return false;
    }
    // In a canonical compacted trie, a singleton leaf at depth m > 0 cannot have an empty sibling
    // at depth m - 1 (otherwise the parent at depth m - 1 would have only 1 key and collapse).
    if siblings_count > 0 {
        let deepest: &Digest32 = siblings_bytes[(siblings_count - 1) * 32..siblings_count * 32]
            .try_into()
            .unwrap();
        if *deepest == EMPTY_PRIV_ROOT {
            return false;
        }
    }
    let mut cur = priv_leaf_hash(pkey, unit_digest);
    for d in (0..siblings_count).rev() {
        let sib: &Digest32 = siblings_bytes[d * 32..(d + 1) * 32].try_into().unwrap();
        cur = if bit_at(pkey, d) == 0 {
            priv_node_hash(d as u8, &cur, sib)
        } else {
            priv_node_hash(d as u8, sib, &cur)
        };
    }
    cur == *root
}

/// Verify that `pkey` is absent from `old_root` and return `Some(new_root)` after inserting
/// `(pkey, unit_digest)`.
pub fn verify_and_insert_priv(
    old_root: &Digest32,
    pkey: &Digest32,
    unit_digest: &Digest32,
    proof: &PrivInsertProof,
) -> Option<Digest32> {
    let mut flat = Vec::with_capacity(proof.siblings.len() * 32);
    for s in &proof.siblings {
        flat.extend_from_slice(s);
    }
    let existing_refs = proof.existing_leaf.as_ref().map(|(k, v)| (k, v));
    verify_and_insert_priv_raw(
        old_root,
        pkey,
        unit_digest,
        existing_refs,
        proof.siblings.len(),
        &flat,
    )
}

/// Zero-copy non-membership check and atomic insertion `(old_root -> new_root)`.
pub fn verify_and_insert_priv_raw(
    old_root: &Digest32,
    pkey: &Digest32,
    unit_digest: &Digest32,
    existing_leaf: Option<(&Digest32, &Digest32)>,
    siblings_count: usize,
    siblings_bytes: &[u8],
) -> Option<Digest32> {
    debug_assert_eq!(siblings_bytes.len(), siblings_count * 32);
    if siblings_count > 256 {
        return None;
    }
    if siblings_count > 0 {
        // Neither an empty slot nor a singleton leaf at depth m > 0 can have an empty sibling at
        // depth m - 1 in a canonical compacted trie.
        let deepest: &Digest32 = siblings_bytes[(siblings_count - 1) * 32..siblings_count * 32]
            .try_into()
            .unwrap();
        if *deepest == EMPTY_PRIV_ROOT {
            return None;
        }
    }

    let my_leaf = priv_leaf_hash(pkey, unit_digest);
    let (mut old_cur, mut new_cur) = match existing_leaf {
        None => {
            if siblings_count == 0 {
                if *old_root != EMPTY_PRIV_ROOT {
                    return None;
                }
                return Some(my_leaf);
            }
            (EMPTY_PRIV_ROOT, my_leaf)
        }
        Some((other_pkey, other_digest)) => {
            let split_d = shared_prefix_len(pkey, other_pkey);
            // Reject duplicate key (`split_d == 256`) or a leaf that does not belong under this
            // `siblings_count`-bit prefix (`split_d < siblings_count`).
            if split_d >= 256 || split_d < siblings_count {
                return None;
            }
            let other_leaf = priv_leaf_hash(other_pkey, other_digest);
            let mut sub = if bit_at(pkey, split_d) == 0 {
                priv_node_hash(split_d as u8, &my_leaf, &other_leaf)
            } else {
                priv_node_hash(split_d as u8, &other_leaf, &my_leaf)
            };
            for d in (siblings_count..split_d).rev() {
                sub = if bit_at(pkey, d) == 0 {
                    priv_node_hash(d as u8, &sub, &EMPTY_PRIV_ROOT)
                } else {
                    priv_node_hash(d as u8, &EMPTY_PRIV_ROOT, &sub)
                };
            }
            (other_leaf, sub)
        }
    };

    for d in (0..siblings_count).rev() {
        let sib: &Digest32 = siblings_bytes[d * 32..(d + 1) * 32].try_into().unwrap();
        if bit_at(pkey, d) == 0 {
            old_cur = priv_node_hash(d as u8, &old_cur, sib);
            new_cur = priv_node_hash(d as u8, &new_cur, sib);
        } else {
            old_cur = priv_node_hash(d as u8, sib, &old_cur);
            new_cur = priv_node_hash(d as u8, sib, &new_cur);
        }
    }

    (old_cur == *old_root).then_some(new_cur)
}

#[derive(Clone, Debug)]
enum TrieNode {
    Leaf {
        pkey: Digest32,
        unit_digest: Digest32,
        hash: Digest32,
    },
    Branch {
        left: Option<u32>,
        right: Option<u32>,
        hash: Digest32,
    },
}

/// Arena-backed canonical compacted 256-bit Sparse Merkle Tree builder (iterative, zero recursion).
#[derive(Clone, Debug, Default)]
pub struct PrivEnvTree {
    nodes: Vec<TrieNode>,
    root_idx: Option<u32>,
    count: u64,
}

impl PrivEnvTree {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> u64 {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    #[inline]
    fn hash_of(&self, idx: Option<u32>) -> Digest32 {
        match idx {
            None => EMPTY_PRIV_ROOT,
            Some(i) => match &self.nodes[i as usize] {
                TrieNode::Leaf { hash, .. } | TrieNode::Branch { hash, .. } => *hash,
            },
        }
    }

    pub fn root(&self) -> Digest32 {
        self.hash_of(self.root_idx)
    }

    fn push_node(&mut self, node: TrieNode) -> u32 {
        let idx = u32::try_from(self.nodes.len()).expect("PrivEnvTree node index fits in u32");
        self.nodes.push(node);
        idx
    }

    /// Look up `pkey`'s stored `unit_digest`, if present.
    pub fn get(&self, pkey: &Digest32) -> Option<Digest32> {
        let mut cur = self.root_idx?;
        let mut depth = 0usize;
        loop {
            match &self.nodes[cur as usize] {
                TrieNode::Leaf {
                    pkey: k,
                    unit_digest,
                    ..
                } => return (k == pkey).then_some(*unit_digest),
                TrieNode::Branch { left, right, .. } => {
                    let next = if bit_at(pkey, depth) == 0 {
                        *left
                    } else {
                        *right
                    }?;
                    cur = next;
                    depth += 1;
                }
            }
        }
    }

    /// Build a membership proof for `pkey` against `self.root()`.
    pub fn membership(&self, pkey: &Digest32) -> Option<PrivMembershipProof> {
        let mut cur = self.root_idx?;
        let mut depth = 0usize;
        let mut siblings = Vec::new();
        loop {
            match &self.nodes[cur as usize] {
                TrieNode::Leaf { pkey: k, .. } => {
                    return (k == pkey).then_some(PrivMembershipProof { siblings });
                }
                TrieNode::Branch { left, right, .. } => {
                    let (child, sib) = if bit_at(pkey, depth) == 0 {
                        (*left, *right)
                    } else {
                        (*right, *left)
                    };
                    siblings.push(self.hash_of(sib));
                    cur = child?;
                    depth += 1;
                }
            }
        }
    }

    /// Insert `(pkey, unit_digest)` into the tree, returning the `PrivInsertProof` that advances
    /// the previous root to the new `self.root()`. Fails if `pkey` is already present.
    pub fn insert(
        &mut self,
        pkey: Digest32,
        unit_digest: Digest32,
    ) -> Result<PrivInsertProof, Error> {
        let leaf_h = priv_leaf_hash(&pkey, &unit_digest);
        let Some(mut cur) = self.root_idx else {
            let idx = self.push_node(TrieNode::Leaf {
                pkey,
                unit_digest,
                hash: leaf_h,
            });
            self.root_idx = Some(idx);
            self.count += 1;
            return Ok(PrivInsertProof {
                existing_leaf: None,
                siblings: Vec::new(),
            });
        };

        // `(branch_idx, depth, dir_bit, sib_hash)`
        let mut path: Vec<(u32, usize, u8, Digest32)> = Vec::new();
        let mut depth = 0usize;

        let (proof, mut attached_child) = loop {
            match self.nodes[cur as usize] {
                TrieNode::Leaf {
                    pkey: other_pkey,
                    unit_digest: other_digest,
                    ..
                } => {
                    if other_pkey == pkey {
                        return Err(Error::Witness(
                            "duplicate private declaration in private environment".into(),
                        ));
                    }
                    let siblings: Vec<Digest32> = path.iter().map(|&(_, _, _, s)| s).collect();
                    let proof = PrivInsertProof {
                        existing_leaf: Some((other_pkey, other_digest)),
                        siblings,
                    };
                    let new_idx = self.push_node(TrieNode::Leaf {
                        pkey,
                        unit_digest,
                        hash: leaf_h,
                    });
                    let split_d = shared_prefix_len(&pkey, &other_pkey);
                    debug_assert!(split_d >= depth && split_d < 256);
                    let (l, r) = if bit_at(&pkey, split_d) == 0 {
                        (Some(new_idx), Some(cur))
                    } else {
                        (Some(cur), Some(new_idx))
                    };
                    let lh = self.hash_of(l);
                    let rh = self.hash_of(r);
                    let mut sub_idx = self.push_node(TrieNode::Branch {
                        left: l,
                        right: r,
                        hash: priv_node_hash(split_d as u8, &lh, &rh),
                    });
                    for d in (depth..split_d).rev() {
                        let (l, r) = if bit_at(&pkey, d) == 0 {
                            (Some(sub_idx), None)
                        } else {
                            (None, Some(sub_idx))
                        };
                        let lh = self.hash_of(l);
                        let rh = self.hash_of(r);
                        sub_idx = self.push_node(TrieNode::Branch {
                            left: l,
                            right: r,
                            hash: priv_node_hash(d as u8, &lh, &rh),
                        });
                    }
                    break (proof, sub_idx);
                }
                TrieNode::Branch { left, right, .. } => {
                    let b = bit_at(&pkey, depth);
                    let (child, sib) = if b == 0 { (left, right) } else { (right, left) };
                    let sib_h = self.hash_of(sib);
                    path.push((cur, depth, b, sib_h));
                    if let Some(next) = child {
                        cur = next;
                        depth += 1;
                    } else {
                        let siblings: Vec<Digest32> = path.iter().map(|&(_, _, _, s)| s).collect();
                        let proof = PrivInsertProof {
                            existing_leaf: None,
                            siblings,
                        };
                        let new_idx = self.push_node(TrieNode::Leaf {
                            pkey,
                            unit_digest,
                            hash: leaf_h,
                        });
                        break (proof, new_idx);
                    }
                }
            }
        };

        for &(branch_idx, d, dir, _) in path.iter().rev() {
            let (new_l, new_r) = match self.nodes[branch_idx as usize] {
                TrieNode::Branch { left, right, .. } => {
                    if dir == 0 {
                        (Some(attached_child), right)
                    } else {
                        (left, Some(attached_child))
                    }
                }
                TrieNode::Leaf { .. } => unreachable!(),
            };
            let lh = self.hash_of(new_l);
            let rh = self.hash_of(new_r);
            let h = priv_node_hash(d as u8, &lh, &rh);
            self.nodes[branch_idx as usize] = TrieNode::Branch {
                left: new_l,
                right: new_r,
                hash: h,
            };
            attached_child = branch_idx;
        }
        self.root_idx = Some(attached_child);
        self.count += 1;
        Ok(proof)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_order_independence_and_proofs() {
        let salt = [0x42u8; 32];
        let entries: Vec<(Digest32, Digest32)> = (0..64u32)
            .map(|i| {
                let k = priv_key(&salt, &i.to_le_bytes());
                let v = sha256(&[b"val", &i.to_le_bytes()]);
                (k, v)
            })
            .collect();

        let mut forward = PrivEnvTree::new();
        assert_eq!(forward.root(), EMPTY_PRIV_ROOT);
        for &(k, v) in &entries {
            let old = forward.root();
            let proof = forward.insert(k, v).unwrap();
            let next = verify_and_insert_priv(&old, &k, &v, &proof).expect("valid insert proof");
            assert_eq!(next, forward.root());
            // Duplicate insertion against the new root is rejected.
            assert!(verify_and_insert_priv(&next, &k, &v, &proof).is_none());
            assert!(forward.insert(k, v).is_err());
        }

        // Reverse insertion order produces the exact same canonical root.
        let mut backward = PrivEnvTree::new();
        for &(k, v) in entries.iter().rev() {
            let old = backward.root();
            let proof = backward.insert(k, v).unwrap();
            let next = verify_and_insert_priv(&old, &k, &v, &proof).unwrap();
            assert_eq!(next, backward.root());
        }
        assert_eq!(forward.root(), backward.root());

        // Every member verifies against the final root, and wrong digests/keys fail.
        let root = forward.root();
        for &(k, v) in &entries {
            let mp = forward.membership(&k).unwrap();
            assert!(verify_priv_membership(&root, &k, &v, &mp));
            let mut bad_v = v;
            bad_v[0] ^= 1;
            assert!(!verify_priv_membership(&root, &k, &bad_v, &mp));
        }
    }

    #[test]
    fn deep_shared_prefix_split_and_tamper_rejection() {
        // Two keys identical in their first 200 bits, differing at bit 200.
        let k1 = [0xAAu8; 32];
        let mut k2 = [0xAAu8; 32];
        k2[25] ^= 0x80;
        let k3 = [0x55u8; 32];
        let v1 = [1u8; 32];
        let v2 = [2u8; 32];
        let v3 = [3u8; 32];

        let mut tree = PrivEnvTree::new();
        let p1 = tree.insert(k1, v1).unwrap();
        let r1 = verify_and_insert_priv(&EMPTY_PRIV_ROOT, &k1, &v1, &p1).unwrap();
        assert_eq!(r1, tree.root());

        let p2 = tree.insert(k2, v2).unwrap();
        let r2 = verify_and_insert_priv(&r1, &k2, &v2, &p2).unwrap();
        assert_eq!(r2, tree.root());

        let p3 = tree.insert(k3, v3).unwrap();
        let r3 = verify_and_insert_priv(&r2, &k3, &v3, &p3).unwrap();
        assert_eq!(r3, tree.root());

        for (k, v) in [(k1, v1), (k2, v2), (k3, v3)] {
            let mp = tree.membership(&k).unwrap();
            assert!(verify_priv_membership(&r3, &k, &v, &mp));
        }

        // Non-canonical empty deepest sibling must be rejected.
        let bad_proof = PrivInsertProof {
            existing_leaf: None,
            siblings: vec![EMPTY_PRIV_ROOT],
        };
        assert!(verify_and_insert_priv(&r3, &[0xFF; 32], &v1, &bad_proof).is_none());
    }
}
