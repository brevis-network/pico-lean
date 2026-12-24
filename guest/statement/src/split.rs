//! Proving one export as several proofs: what a leaf commits, how the aggregator ties the
//! leaves together, and the byte layouts of both.
//!
//! A *leaf* checks one segment of the private declarations
//! ([`check_leaf`](crate::check_leaf)). Besides public declarations it may load *assumed* ones:
//! private declarations that an earlier leaf checks, present here through their interface and
//! never checked here. It commits a [`LeafRecord`]. The *aggregator* ([`aggregate`]) is given
//! every leaf's lists, rebuilds every record from them, and returns the claims to make and the
//! [`PublicStatement`] to commit: the fields of the statement the unsplit check commits for the
//! same theorem, under the split's checker identity
//! ([`checker_id_split`](crate::checker_id_split)) in place of the single run's.
//!
//! # The tie
//!
//! What binds an assumed declaration to the leaf that checked it is in one place, the items
//! from [`ListEntry`] to [`Walk`]:
//!
//! - A leaf commits to the list of `(name key, unit digest)` of everything it assumed and to
//!   the list of everything it established ([`list_digest`]).
//! - The aggregator walks the leaves in order with a write-once map from name key to unit
//!   digest. Every assumed entry must be in the map with the same digest; every established
//!   entry is inserted, and a name already present is refused.
//!
//! So after any number of leaves the map holds exactly what they established, no name twice,
//! and a leaf can have assumed only what an earlier leaf established with the same content.
//! A change of the tie (a Merkle root as the commitment to the established list, say) stays
//! within these items and the two commitments of the record.

use sha2::{Digest, Sha256};

use crate::{
    merkle::{MembershipProof, NonMembershipProof},
    sha256, DetMap, Digest32, Error, PublicStatement, Reader, FORMAT_VERSION, LEAN_EXPORT_FORMAT,
};

const DOMAIN_CONTEXT: &[u8] = b"pico-lean/split-context/v1\0";
const DOMAIN_ASSUMED: &[u8] = b"pico-lean/split-assumed/v1\0";
const DOMAIN_ESTABLISHED: &[u8] = b"pico-lean/split-established/v1\0";

// ---------------------------------------------------------------------------------------------
// The tie.

/// One entry of a leaf's assumed or established list: the structured key of a declaration name
/// ([`name_key_of_str`](crate::name_key_of_str)) and the digest of the unit it belongs to (the
/// whole inductive block for its members), as `canon` computes both.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListEntry {
    pub key: Vec<u8>,
    pub digest: Digest32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ListKind {
    /// What a leaf loaded without checking it, in the order of its export.
    Assumed,
    /// What a leaf type-checked, in the order it checked it.
    Established,
}

/// Hashes a list one entry at a time: the kind's tag, the number of entries, then each entry as
/// its key's length, the key and the digest. The encoding is injective, and the two kinds never
/// hash alike, the empty lists included.
pub(crate) struct ListHasher(Sha256);

impl ListHasher {
    pub(crate) fn new(kind: ListKind, len: usize) -> Self {
        let mut h = Sha256::new();
        h.update(match kind {
            ListKind::Assumed => DOMAIN_ASSUMED,
            ListKind::Established => DOMAIN_ESTABLISHED,
        });
        h.update((len as u64).to_le_bytes());
        Self(h)
    }

    /// The bytes of one entry, written here and nowhere else.
    pub(crate) fn entry(&mut self, e: &ListEntry) {
        self.entry_parts(&e.key, &e.digest);
    }

    pub(crate) fn entry_parts(&mut self, key: &[u8], digest: &Digest32) {
        self.0.update((key.len() as u64).to_le_bytes());
        self.0.update(key);
        self.0.update(digest);
    }

    pub(crate) fn finish(self) -> Digest32 {
        self.0.finalize().into()
    }
}

/// A leaf's commitment to one of its two lists.
pub fn list_digest(kind: ListKind, entries: &[ListEntry]) -> Digest32 {
    let mut h = ListHasher::new(kind, entries.len());
    entries.iter().for_each(|e| h.entry(e));
    h.finish()
}

/// The aggregator's walk over the leaves: every name established so far, with its unit digest
/// and the last leaf that assumed it (0 for none).
///
/// Every established name has to enter this map, and once only, for two reasons. It is what an
/// assumed declaration is held to. And it gives a leaf's staging rule its premise
/// (`checker::check_block_staging`): what a leaf assumes was checked by an earlier leaf, so it
/// names only what was in the map or public by then, and the leaf cannot establish an
/// inductive block under one of those names afterwards. A tie that replaces the map has to keep
/// both.
struct Walk<'r> {
    established: DetMap<&'r [u8], (&'r Digest32, u64)>,
    leaves: u64,
}

impl<'r> Walk<'r> {
    /// One more leaf. What it assumed must have been established by the leaves before it, with
    /// the same digest; what it established enters the map, each name once and for all. Returns
    /// the digests of its two lists, hashed in the same pass.
    fn leaf(&mut self, leaf: &'r AggLeaf) -> Result<(Digest32, Digest32), Error> {
        self.leaves += 1;
        let mut h = ListHasher::new(ListKind::Assumed, leaf.assumed.len());
        for e in &leaf.assumed {
            h.entry(e);
            match self.established.get_mut(e.key.as_slice()) {
                None => {
                    return Err(Error::Witness(
                        "a leaf assumes a declaration that no earlier leaf established".into(),
                    ))
                }
                Some((digest, _)) if **digest != e.digest => {
                    return Err(Error::Witness(
                        "a leaf assumes a declaration that was established with another digest"
                            .into(),
                    ))
                }
                Some((_, assumed_by)) if *assumed_by == self.leaves => {
                    return Err(Error::Witness(
                        "a name is twice in a leaf's assumed list".into(),
                    ))
                }
                Some((_, assumed_by)) => *assumed_by = self.leaves,
            }
        }
        let assumed_digest = h.finish();

        // A leaf that establishes nothing adds nothing; it is not a leaf of any honest split.
        if leaf.established.is_empty() {
            return Err(Error::Witness("a leaf establishes nothing".into()));
        }
        let mut h = ListHasher::new(ListKind::Established, leaf.established.len());
        for e in &leaf.established {
            h.entry(e);
            use std::collections::hash_map::Entry;
            match self.established.entry(e.key.as_slice()) {
                Entry::Occupied(_) => {
                    return Err(Error::Witness("a name is established twice".into()))
                }
                Entry::Vacant(slot) => slot.insert((&e.digest, 0)),
            };
        }
        Ok((assumed_digest, h.finish()))
    }

    /// Stream one leaf directly from a raw `PLA\x01` request cursor without allocating any
    /// `ListEntry` or key `Vec<u8>`. Also checks the leaf's target report against `target_key`.
    fn leaf_raw(
        &mut self,
        r: &mut Reader<'r>,
        target_key: &[u8],
    ) -> Result<StreamedLeafParts, Error> {
        self.leaves += 1;

        let n_assumed = r.count()?;
        let mut h = ListHasher::new(ListKind::Assumed, n_assumed);
        for _ in 0..n_assumed {
            let key = r.byte_slice()?;
            let digest = r.digest_ref()?;
            h.entry_parts(key, digest);
            match self.established.get_mut(key) {
                None => {
                    return Err(Error::Witness(
                        "a leaf assumes a declaration that no earlier leaf established".into(),
                    ))
                }
                Some((prev, _)) if **prev != *digest => {
                    return Err(Error::Witness(
                        "a leaf assumes a declaration that was established with another digest"
                            .into(),
                    ))
                }
                Some((_, assumed_by)) if *assumed_by == self.leaves => {
                    return Err(Error::Witness(
                        "a name is twice in a leaf's assumed list".into(),
                    ))
                }
                Some((_, assumed_by)) => *assumed_by = self.leaves,
            }
        }
        let assumed_digest = h.finish();

        let n_established = r.count()?;
        if n_established == 0 {
            return Err(Error::Witness("a leaf establishes nothing".into()));
        }
        let est_start = r.pos;
        let mut h = ListHasher::new(ListKind::Established, n_established);
        let mut target_index_found: Option<u32> = None;
        for idx in 0..n_established {
            let key = r.byte_slice()?;
            let digest = r.digest_ref()?;
            h.entry_parts(key, digest);
            if key == target_key {
                target_index_found = u32::try_from(idx).ok();
            }
            use std::collections::hash_map::Entry;
            match self.established.entry(key) {
                Entry::Occupied(_) => {
                    return Err(Error::Witness("a name is established twice".into()))
                }
                Entry::Vacant(slot) => slot.insert((digest, 0)),
            };
        }
        let _ = est_start;
        let established_digest = h.finish();
        let target = target_report(r)?;
        let salt = r.digest()?;
        let statement_digest = target
            .and_then(|t| (target_index_found == Some(t.index)).then_some(t.statement_digest));
        Ok((
            assumed_digest,
            established_digest,
            target,
            salt,
            statement_digest,
        ))
    }
}

/// What `Walk::leaf_raw` returns: the digests of the leaf's assumed and established lists, its
/// target report if it has one, its salt, and the statement digest where the target was among
/// what the leaf established.
type StreamedLeafParts = (
    Digest32,
    Digest32,
    Option<TargetReport>,
    Digest32,
    Option<Digest32>,
);

// ---------------------------------------------------------------------------------------------
// The leaf.

/// What every leaf of one proof must agree on: the checker, the public environment and the
/// admitted axioms. Computed here and nowhere else, by the leaf from what it enforced and by
/// the aggregator from its request.
pub fn split_context(
    checker_id: &Digest32,
    public_env_root: &Digest32,
    axiom_whitelist_digest: &Digest32,
) -> Digest32 {
    sha256(&[
        DOMAIN_CONTEXT,
        checker_id,
        public_env_root,
        axiom_whitelist_digest,
    ])
}

/// The host's claim of how each declaration of a leaf's export is bound. Keys are structured
/// name keys; one entry per declaration name.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LeafWitness {
    /// The leaf count of the public-environment tree.
    pub leaf_count: u64,
    /// Public names, each with its membership proof.
    pub public: Vec<(Vec<u8>, MembershipProof)>,
    /// Names the leaf assumes. No proof: the leaf commits the name with the digest it computes.
    pub assumed: Vec<Vec<u8>>,
    /// Names the leaf establishes, each with the proof that it is not a public name.
    pub established: Vec<(Vec<u8>, NonMembershipProof)>,
}

// `PLW\x01` is the single run's witness and `PLW\x02` a chained segment's.
pub(crate) const LEAF_WITNESS_MAGIC: &[u8; 4] = b"PLW\x03";

/// The leaf witness as the guest reads it, in the layout of [`encode_witness`](crate::encode_witness)
/// with the list of assumed keys between the two lists of proofs.
#[cfg(feature = "host")]
pub fn encode_leaf_witness(w: &LeafWitness) -> Vec<u8> {
    use crate::wire;
    let mut out = LEAF_WITNESS_MAGIC.to_vec();
    out.extend_from_slice(&w.leaf_count.to_le_bytes());
    wire::count(&mut out, w.public.len());
    for (k, p) in &w.public {
        wire::bytes(&mut out, k);
        wire::path(&mut out, p);
    }
    wire::count(&mut out, w.assumed.len());
    for k in &w.assumed {
        wire::bytes(&mut out, k);
    }
    wire::count(&mut out, w.established.len());
    for (k, p) in &w.established {
        wire::bytes(&mut out, k);
        wire::neighbor(&mut out, &p.left);
        wire::neighbor(&mut out, &p.right);
    }
    out
}

pub fn decode_leaf_witness(b: &[u8]) -> Result<LeafWitness, Error> {
    let mut r = Reader { b, pos: 0 };
    if r.take(4)? != LEAF_WITNESS_MAGIC {
        return Err(Error::Decode("leaf witness: bad magic".into()));
    }
    let leaf_count = r.u64()?;
    let n = r.count()?;
    let mut public = Vec::with_capacity(n);
    for _ in 0..n {
        public.push((r.bytes()?, r.path()?));
    }
    let n = r.count()?;
    let mut assumed = Vec::with_capacity(n);
    for _ in 0..n {
        assumed.push(r.bytes()?);
    }
    let n = r.count()?;
    let mut established = Vec::with_capacity(n);
    for _ in 0..n {
        let key = r.bytes()?;
        established.push((
            key,
            NonMembershipProof {
                left: r.neighbor()?,
                right: r.neighbor()?,
            },
        ));
    }
    if r.pos != b.len() {
        return Err(Error::Decode("leaf witness: trailing bytes".into()));
    }
    Ok(LeafWitness {
        leaf_count,
        public,
        assumed,
        established,
    })
}

pub const LEAF_RECORD_LEN: usize = 173;
const LEAF_RECORD_MAGIC: &[u8; 4] = b"PLLF";
const LEAF_RECORD_VERSION: u32 = 1;

/// A leaf's report of the request's target: which entry of its established list the target is,
/// and the target's statement digest. A leaf can only report a theorem it established.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetReport {
    /// The index of the target's entry in the leaf's established list.
    pub index: u32,
    /// `Analysis::statement` of the target.
    pub statement_digest: Digest32,
}

/// What a leaf commits, once, only on success.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeafRecord {
    /// [`split_context`] of what the leaf enforced.
    pub context: Digest32,
    /// The commitment to the list of everything the leaf assumed ([`list_digest`]).
    pub assumed_commitment: Digest32,
    /// The commitment to the list of everything the leaf established ([`list_digest`]).
    pub established_commitment: Digest32,
    /// The report of the request's target, if the leaf established it.
    pub target: Option<TargetReport>,
    /// The leaf's first input, committed so that nobody can test a guess of the record against
    /// what the final proof shows of it.
    pub salt: [u8; 32],
}

impl LeafRecord {
    /// The committed bytes, and the only place their layout is written down: magic, version,
    /// context, the two commitments, whether the target is reported, its index and statement
    /// digest (or zeros), the salt.
    pub fn encode(&self) -> [u8; LEAF_RECORD_LEN] {
        let mut out = [0u8; LEAF_RECORD_LEN];
        out[0..4].copy_from_slice(LEAF_RECORD_MAGIC);
        out[4..8].copy_from_slice(&LEAF_RECORD_VERSION.to_le_bytes());
        out[8..40].copy_from_slice(&self.context);
        out[40..72].copy_from_slice(&self.assumed_commitment);
        out[72..104].copy_from_slice(&self.established_commitment);
        if let Some(t) = &self.target {
            out[104] = 1;
            out[105..109].copy_from_slice(&t.index.to_le_bytes());
            out[109..141].copy_from_slice(&t.statement_digest);
        }
        out[141..173].copy_from_slice(&self.salt);
        out
    }

    pub fn decode(b: &[u8]) -> Result<Self, Error> {
        let mut r = Reader { b, pos: 0 };
        if r.take(4)? != LEAF_RECORD_MAGIC {
            return Err(Error::Decode("leaf record: bad magic".into()));
        }
        if r.u32()? != LEAF_RECORD_VERSION {
            return Err(Error::Decode("leaf record: unknown version".into()));
        }
        let context = r.digest()?;
        let assumed_commitment = r.digest()?;
        let established_commitment = r.digest()?;
        let target = target_report(&mut r)?;
        let salt = r.digest()?;
        if r.pos != b.len() {
            return Err(Error::Decode("leaf record: trailing bytes".into()));
        }
        Ok(Self {
            context,
            assumed_commitment,
            established_commitment,
            target,
            salt,
        })
    }

    /// SHA-256 of the committed bytes: what a claim of this record names.
    pub fn digest(&self) -> Digest32 {
        sha256(&[&self.encode()])
    }
}

/// A flag, an index and a digest: the report if the flag is set; otherwise the index and the
/// digest must be zero, so that "no report" has one encoding.
fn target_report(r: &mut Reader<'_>) -> Result<Option<TargetReport>, Error> {
    let present = r.flag()?;
    let index = r.u32()?;
    let statement_digest = r.digest()?;
    match (present, index, statement_digest) {
        (true, index, statement_digest) => Ok(Some(TargetReport {
            index,
            statement_digest,
        })),
        (false, 0, d) if d == [0; 32] => Ok(None),
        _ => Err(Error::Decode(
            "a target report where the flag says none".into(),
        )),
    }
}

// ---------------------------------------------------------------------------------------------
// The aggregator.

/// One leaf program the aggregator may claim, and the checker that program runs. The table of
/// these is a constant of the aggregator's source, never input: the verifier pins only the
/// aggregator, so a leaf id taken from input would let the prover name any program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeafProgram {
    /// The leaf ELF's program id, as the eight words `verify_pico_proof` takes.
    pub leaf_id: [u32; 8],
    /// The identity of the checker inside that ELF: a leaf's is
    /// [`checker_id_split`](crate::checker_id_split), not the single run's
    /// [`checker_id`](crate::checker_id).
    pub checker_id: Digest32,
}

/// The order of the field the proof system works in (KoalaBear).
pub const FIELD_ORDER: u32 = 0x7f00_0001;

/// Whether every word of a program id is a reduced field element. The claim reduces the words
/// into the field, so an id with a larger word would name the same program as its reduced form.
pub const fn leaf_id_is_canonical(id: &[u32; 8]) -> bool {
    let mut i = 0;
    while i < 8 {
        if id[i] >= FIELD_ORDER {
            return false;
        }
        i += 1;
    }
    true
}

/// What the aggregator is told about one leaf: the two lists the leaf hashed, and the rest of
/// its record apart from the context.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AggLeaf {
    pub assumed: Vec<ListEntry>,
    pub established: Vec<ListEntry>,
    pub target: Option<TargetReport>,
    pub salt: [u8; 32],
}

/// The aggregator's input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AggRequest {
    /// The row of the aggregator's table of leaf programs, for all leaves.
    pub checker: u8,
    pub target: String,
    pub public_env_root: Digest32,
    pub axiom_whitelist_digest: Digest32,
    /// The leaves, each after the leaves whose declarations it assumes.
    pub leaves: Vec<AggLeaf>,
}

const AGG_REQUEST_MAGIC: &[u8; 4] = b"PLA\x01";

impl AggRequest {
    #[cfg(feature = "host")]
    pub fn encode(&self) -> Vec<u8> {
        use crate::wire;
        fn list(out: &mut Vec<u8>, entries: &[ListEntry]) {
            wire::count(out, entries.len());
            for e in entries {
                wire::bytes(out, &e.key);
                out.extend_from_slice(&e.digest);
            }
        }
        let mut out = AGG_REQUEST_MAGIC.to_vec();
        out.push(self.checker);
        crate::put_str(&mut out, &self.target);
        out.extend_from_slice(&self.public_env_root);
        out.extend_from_slice(&self.axiom_whitelist_digest);
        wire::count(&mut out, self.leaves.len());
        for leaf in &self.leaves {
            list(&mut out, &leaf.assumed);
            list(&mut out, &leaf.established);
            out.push(leaf.target.is_some() as u8);
            let (index, digest) = leaf
                .target
                .map_or((0, [0; 32]), |t| (t.index, t.statement_digest));
            out.extend_from_slice(&index.to_le_bytes());
            out.extend_from_slice(&digest);
            out.extend_from_slice(&leaf.salt);
        }
        out
    }

    /// The request for these leaves in this order, as an honest host builds it from the native
    /// runs of the leaf check.
    #[cfg(feature = "host")]
    pub fn from_leaves(
        checker: u8,
        request: &crate::GuestRequest,
        leaves: &[crate::checker::LeafChecked],
    ) -> Self {
        Self {
            checker,
            target: request.target.clone(),
            public_env_root: request.public_env_root,
            axiom_whitelist_digest: crate::axiom_whitelist_digest(&request.axiom_whitelist),
            leaves: leaves
                .iter()
                .map(|l| AggLeaf {
                    assumed: l.assumed.clone(),
                    established: l.established.clone(),
                    target: l.record.target,
                    salt: l.record.salt,
                })
                .collect(),
        }
    }

    /// What the aggregator's run will cost on this request, in the units its work is linear
    /// in. Its map does one operation per entry.
    #[cfg(feature = "host")]
    pub fn work(&self) -> AggWork {
        let list = |tag: &[u8], entries: &[ListEntry]| -> u64 {
            (tag.len() + 8) as u64
                + entries
                    .iter()
                    .map(|e| (8 + e.key.len() + 32) as u64)
                    .sum::<u64>()
        };
        AggWork {
            leaves: self
                .leaves
                .iter()
                .map(|l| LeafWork {
                    assumed: l.assumed.len() as u64,
                    established: l.established.len() as u64,
                    bytes_hashed: list(DOMAIN_ASSUMED, &l.assumed)
                        + list(DOMAIN_ESTABLISHED, &l.established)
                        + LEAF_RECORD_LEN as u64,
                })
                .collect(),
            request_bytes: self.encode().len() as u64,
        }
    }
}

/// [`AggRequest::work`] for one leaf.
#[cfg(feature = "host")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeafWork {
    /// Entries of the assumed list: one map lookup each.
    pub assumed: u64,
    /// Entries of the established list: one map insertion each.
    pub established: u64,
    /// Bytes SHA-256 is run over for this leaf: its two lists and its record.
    pub bytes_hashed: u64,
}

/// [`AggRequest::work`].
#[cfg(feature = "host")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AggWork {
    pub leaves: Vec<LeafWork>,
    /// The size of the encoded request, which the guest reads and decodes.
    pub request_bytes: u64,
}

#[cfg(feature = "host")]
impl AggWork {
    /// Map operations in all: one per entry of every list.
    pub fn entries(&self) -> u64 {
        self.leaves.iter().map(|l| l.assumed + l.established).sum()
    }

    /// Bytes hashed in all, the context included.
    pub fn bytes_hashed(&self) -> u64 {
        (DOMAIN_CONTEXT.len() + 96) as u64 + self.leaves.iter().map(|l| l.bytes_hashed).sum::<u64>()
    }
}

pub fn decode_agg_request(b: &[u8]) -> Result<AggRequest, Error> {
    fn list(r: &mut Reader<'_>) -> Result<Vec<ListEntry>, Error> {
        let n = r.count()?;
        let mut entries = Vec::with_capacity(n);
        for _ in 0..n {
            entries.push(ListEntry {
                key: r.bytes()?,
                digest: r.digest()?,
            });
        }
        Ok(entries)
    }
    let mut r = Reader { b, pos: 0 };
    if r.take(4)? != AGG_REQUEST_MAGIC {
        return Err(Error::Decode("aggregator request: bad magic".into()));
    }
    let checker = r.take(1)?[0];
    let target = r.string()?;
    let public_env_root = r.digest()?;
    let axiom_whitelist_digest = r.digest()?;
    let n = r.count()?;
    let mut leaves = Vec::with_capacity(n);
    for _ in 0..n {
        leaves.push(AggLeaf {
            assumed: list(&mut r)?,
            established: list(&mut r)?,
            target: target_report(&mut r)?,
            salt: r.digest()?,
        });
    }
    if r.pos != b.len() {
        return Err(Error::Decode("aggregator request: trailing bytes".into()));
    }
    Ok(AggRequest {
        checker,
        target,
        public_env_root,
        axiom_whitelist_digest,
        leaves,
    })
}

/// One claim the aggregator makes: that a complete, successful run of the program `leaf_id`
/// committed bytes whose SHA-256 is `record_digest`. The two arguments of `verify_pico_proof`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claim {
    pub leaf_id: [u32; 8],
    pub record_digest: Digest32,
}

/// What the aggregator does on success: make the claims, in order, then commit the statement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Aggregated {
    pub claims: Vec<Claim>,
    pub statement: PublicStatement,
}

/// The aggregator's whole logic, as a function of its input. `programs` is the aggregator's
/// constant table of leaf programs.
///
/// It never reads a leaf's committed bytes: it builds each [`LeafRecord`] from its own context
/// and the lists it walks, and claims the hash of what it built. A leaf whose lists, context,
/// target report or salt differ from these committed another record, which no claim names.
pub fn aggregate(programs: &[LeafProgram], request: &AggRequest) -> Result<Aggregated, Error> {
    let program = programs
        .get(request.checker as usize)
        .ok_or_else(|| Error::Policy("no leaf program for this checker".into()))?;
    if !leaf_id_is_canonical(&program.leaf_id) {
        return Err(Error::Policy("the leaf program id is not canonical".into()));
    }
    // One context for every leaf: the same checker, public environment and admitted axioms.
    let context = split_context(
        &program.checker_id,
        &request.public_env_root,
        &request.axiom_whitelist_digest,
    );
    let target_key = crate::name_key_of_str(&request.target);
    // The map at its final size from the start. The guest's allocator does not merge freed
    // blocks, so every table outgrown on the way would be heap lost for the rest of the run.
    let names = request.leaves.iter().map(|l| l.established.len()).sum();
    let mut walk = Walk {
        established: DetMap::with_capacity_and_hasher(names, Default::default()),
        leaves: 0,
    };
    let mut claims = Vec::with_capacity(request.leaves.len());
    let mut statement_digest = None;
    for leaf in &request.leaves {
        let (assumed_commitment, established_commitment) = walk.leaf(leaf)?;
        let record = LeafRecord {
            context,
            assumed_commitment,
            established_commitment,
            target: leaf.target,
            salt: leaf.salt,
        };
        claims.push(Claim {
            leaf_id: program.leaf_id,
            record_digest: record.digest(),
        });
        // The statement comes from the leaf that established the target, and from no other: a
        // report counts only if its index points at the target's name in the leaf's
        // established list. No name is established twice, so at most one report counts.
        if let Some(t) = leaf.target {
            let entry = leaf.established.get(t.index as usize);
            if entry.is_some_and(|e| e.key == target_key) {
                statement_digest = Some(t.statement_digest);
            }
        }
    }
    let statement_digest = statement_digest
        .ok_or_else(|| Error::Policy("no leaf reports the target as one it established".into()))?;
    Ok(Aggregated {
        claims,
        statement: PublicStatement {
            format_version: FORMAT_VERSION,
            checker_id: program.checker_id,
            lean_export_format: LEAN_EXPORT_FORMAT.to_string(),
            target: request.target.clone(),
            statement_digest,
            public_env_root: request.public_env_root,
            axiom_whitelist_digest: request.axiom_whitelist_digest,
        },
    })
}

/// Zero-copy streaming counterpart of `decode_agg_request` + [`aggregate`].
///
/// Pass 1 validates all framing and trailing bytes (preserving exact `Error::Decode` precedence
/// before any `Error::Policy` / `Error::Witness` error) and counts total established entries so
/// the walk map allocates once at final capacity. Pass 2 borrows `&[u8]` keys and `&Digest32`
/// directly from `b` with zero per-entry heap allocations.
pub fn aggregate_raw(programs: &[LeafProgram], b: &[u8]) -> Result<Aggregated, Error> {
    fn skip_list(r: &mut Reader<'_>) -> Result<usize, Error> {
        let n = r.count()?;
        for _ in 0..n {
            let _ = r.byte_slice()?;
            let _ = r.digest_ref()?;
        }
        Ok(n)
    }

    // Pass 1: validate framing & trailing bytes, count total established entries.
    let mut r = Reader { b, pos: 0 };
    if r.take(4)? != AGG_REQUEST_MAGIC {
        return Err(Error::Decode("aggregator request: bad magic".into()));
    }
    let checker = r.take(1)?[0];
    let target = r.string()?;
    let public_env_root = r.digest()?;
    let axiom_whitelist_digest = r.digest()?;
    let n_leaves = r.count()?;
    let leaves_start = r.pos;
    let mut total_established = 0usize;
    for _ in 0..n_leaves {
        let _ = skip_list(&mut r)?;
        total_established = total_established.saturating_add(skip_list(&mut r)?);
        let _ = target_report(&mut r)?;
        let _ = r.digest_ref()?;
    }
    if r.pos != b.len() {
        return Err(Error::Decode("aggregator request: trailing bytes".into()));
    }

    // Policy checks identical to `aggregate`.
    let program = programs
        .get(checker as usize)
        .ok_or_else(|| Error::Policy("no leaf program for this checker".into()))?;
    if !leaf_id_is_canonical(&program.leaf_id) {
        return Err(Error::Policy("the leaf program id is not canonical".into()));
    }
    let context = split_context(
        &program.checker_id,
        &public_env_root,
        &axiom_whitelist_digest,
    );
    let target_key = crate::name_key_of_str(&target);

    // Pass 2: zero-copy walk directly over `b`.
    let mut walk = Walk {
        established: DetMap::with_capacity_and_hasher(total_established, Default::default()),
        leaves: 0,
    };
    let mut claims = Vec::with_capacity(n_leaves);
    let mut statement_digest = None;
    let mut r = Reader {
        b,
        pos: leaves_start,
    };
    for _ in 0..n_leaves {
        let (assumed_commitment, established_commitment, leaf_target, salt, stmt) =
            walk.leaf_raw(&mut r, &target_key)?;
        let record = LeafRecord {
            context,
            assumed_commitment,
            established_commitment,
            target: leaf_target,
            salt,
        };
        claims.push(Claim {
            leaf_id: program.leaf_id,
            record_digest: record.digest(),
        });
        if let Some(d) = stmt {
            statement_digest = Some(d);
        }
    }
    let statement_digest = statement_digest
        .ok_or_else(|| Error::Policy("no leaf reports the target as one it established".into()))?;
    Ok(Aggregated {
        claims,
        statement: PublicStatement {
            format_version: FORMAT_VERSION,
            checker_id: program.checker_id,
            lean_export_format: LEAN_EXPORT_FORMAT.to_string(),
            target,
            statement_digest,
            public_env_root,
            axiom_whitelist_digest,
        },
    })
}
