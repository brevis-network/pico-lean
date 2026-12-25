//! What a pico-lean proof states, and how the guest and the verifier compute it the same way.
//!
//! The verifier reads a Lean export as NDJSON and the guest reads the binary encoding of the same
//! records. The two front ends decode into one record type and insert through one routine of the
//! `nanoda_lib` parser (a test compares the results field by field on real exports, when it is
//! given some), and both sides hash the parsed declarations with [`canon`], so a field the
//! checker uses is a field the digest binds.

// The two allows are here and not at the lines they cover: the committed guest ELFs record the
// line numbers of those files at their panics, and a line added above one would move them.
#[allow(clippy::type_complexity)]
pub mod canon;
pub mod checker;
#[allow(clippy::manual_contains)]
pub mod merkle;
#[cfg(feature = "host")]
pub mod pubenv;
pub mod split;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub use canon::{axiom_whitelist_digest, name_key_of_str, parse_export_binary};
#[cfg(feature = "host")]
pub use canon::{axiom_whitelist_from, encode_export, export_format_version, parse_export};
#[cfg(feature = "host")]
pub use checker::{
    build_leaf_witness, build_witness, check_export, check_export_binary_observed,
    check_export_binary_sealed_observed, check_leaf_ndjson, check_leaf_observed,
    passes_without_sealing, UNFOLDING_ADVICE,
};
pub use checker::{
    check_export_binary, check_export_binary_raw_witness, check_leaf, check_leaf_with,
    check_parsed_export_raw_witness, check_parsed_leaf_raw_witness,
    check_parsed_leaf_raw_witness_with, CheckEvent, Class, LeafChecked, LeafOptions,
    LEAF_SEALS_CHECKED_THEOREMS,
};
pub use merkle::{EnvLeaf, MembershipProof, NeighborProof, NonMembershipProof, PublicEnvTree};
pub use split::{
    aggregate, aggregate_raw, decode_agg_request, decode_leaf_witness, leaf_id_is_canonical,
    list_digest, split_context, AggLeaf, AggRequest, Aggregated, Claim, LeafProgram, LeafRecord,
    LeafWitness, ListEntry, ListKind, TargetReport, LEAF_RECORD_LEN,
};
#[cfg(feature = "host")]
pub use split::{encode_leaf_witness, AggWork, LeafWork};

/// Deterministic hash collections (no `RandomState`, which needs an entropy source the guest
/// does not have). Uses `FxHasher` for fast deterministic hashing in the RISC-V guest.
pub type DetMap<K, V> =
    std::collections::HashMap<K, V, std::hash::BuildHasherDefault<rustc_hash::FxHasher>>;
pub type DetSet<K> =
    std::collections::HashSet<K, std::hash::BuildHasherDefault<rustc_hash::FxHasher>>;

/// The version of the [`PublicStatement`] layout, its first field. Version 1 ended in a 32-byte
/// `verifier_challenge`, which is gone; nothing else differs, and a decoder of one version
/// refuses the other. The number tells the two layouts apart on its own, so the checker
/// identities did not move with it: neither [`GUEST_VERSION`] nor [`SPLIT_VERSION`] changed,
/// because what the checkers accept did not.
pub const FORMAT_VERSION: u32 = 2;

/// The checker the guest runs: nanoda_lib at this commit, with `vendor/PATCHES.md` applied, and
/// this guest version. Changing either changes `checker_id`, and [`checker_id_split`] with it.
pub const NANODA_COMMIT: &str = "7aa17cf6d5aca6a298db935f5a317076db2d1e25";
pub const NANODA_PATCH: &str =
    "pub-inductive-fields-v1+binary-export-v2+block-types-are-not-containers-v1+iterative-compact-dag-v1+let-fvar-infer-v1+proj-cheap-whnf-v1";
pub const GUEST_VERSION: &str = "pico-lean-guest 0.3.1";
/// The version of the two programs of a proof made in several parts, the leaf and the
/// aggregator. They share `guest/statement` with the single-run guest but not its identity:
/// this enters [`checker_id_split`] where [`GUEST_VERSION`] enters [`checker_id`].
pub const SPLIT_VERSION: &str = "pico-lean-split 0.1.0";

/// The axioms admitted by default; `sorryAx` is never admitted, whatever the whitelist says.
pub const DEFAULT_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
pub const NEVER_ADMITTED: &str = "sorryAx";

/// The only export format the guest accepts; committed as a constant, not as the prover's claim.
pub const LEAN_EXPORT_FORMAT: &str = "3.1.0";

/// Names nanoda's kernel extensions treat specially (its `NameCache`), plus `Eq`/`Eq.refl`.
/// The guest refuses a private declaration under one of these names. That the public environment
/// declares them all, as clean leaves, is checked where the verifier builds its tree
/// (`pubenv::build_public_env_with`, `strict`), not in the guest.
pub const KERNEL_NAMES: [&str; 33] = [
    "eagerReduce",
    "Quot",
    "Quot.mk",
    "Quot.lift",
    "Quot.ind",
    "String",
    "String.ofList",
    "Nat",
    "Nat.zero",
    "Nat.succ",
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.pow",
    "Nat.mod",
    "Nat.div",
    "Nat.beq",
    "Nat.ble",
    "Nat.gcd",
    "Nat.xor",
    "Nat.land",
    "Nat.lor",
    "Nat.shiftLeft",
    "Nat.shiftRight",
    "Bool.true",
    "Bool.false",
    "Char",
    "Char.ofNat",
    "List",
    "List.nil",
    "List.cons",
    "Eq",
    "Eq.refl",
];

pub type Digest32 = [u8; 32];

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    Parse(String),
    Encoding(String),
    Policy(String),
    Witness(String),
    Decode(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Parse(s) => write!(f, "parse: {s}"),
            Error::Encoding(s) => write!(f, "encoding: {s}"),
            Error::Policy(s) => write!(f, "policy: {s}"),
            Error::Witness(s) => write!(f, "witness: {s}"),
            Error::Decode(s) => write!(f, "decode: {s}"),
        }
    }
}

impl std::error::Error for Error {}

pub(crate) fn sha256(parts: &[&[u8]]) -> Digest32 {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

/// The identity of the checker the single-run guest runs: nanoda at [`NANODA_COMMIT`] with
/// [`NANODA_PATCH`], and [`GUEST_VERSION`]. Its statement carries it.
pub fn checker_id() -> Digest32 {
    sha256(&[
        b"pico-lean/checker/v1\0",
        NANODA_COMMIT.as_bytes(),
        b"\0",
        NANODA_PATCH.as_bytes(),
        b"\0",
        GUEST_VERSION.as_bytes(),
    ])
}

/// The identity of the checker of a proof made in several parts, which every leaf's context and
/// the aggregator's statement carry: [`checker_id_split_with`] the setting as this build has
/// it. It is not [`checker_id`]: a leaf seals the theorems it has checked and the single run
/// does not, so the two accept different proofs ([`LEAF_SEALS_CHECKED_THEOREMS`]).
pub fn checker_id_split() -> Digest32 {
    checker_id_split_with(LEAF_SEALS_CHECKED_THEOREMS)
}

/// The identity of a split checker: nanoda at [`NANODA_COMMIT`] with [`NANODA_PATCH`],
/// [`SPLIT_VERSION`], and whether a leaf treats a theorem as an axiom of its type from the
/// moment it is checked. The setting changes which proofs are accepted, so it is part of the
/// identity: what is committed under one setting is never the bytes of what is committed under
/// the other.
pub fn checker_id_split_with(leaf_seals: bool) -> Digest32 {
    sha256(&[
        b"pico-lean/checker/split/v1\0",
        NANODA_COMMIT.as_bytes(),
        b"\0",
        NANODA_PATCH.as_bytes(),
        b"\0",
        SPLIT_VERSION.as_bytes(),
        b"\0",
        &[leaf_seals as u8],
    ])
}

/// An axiom the verifier admits: its full Lean name and the digest of its declaration (name,
/// universe parameters and type), so a stronger axiom under the same name does not pass.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AxiomSpec {
    pub name: String,
    pub digest: Digest32,
}

/// The public part of the guest input.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GuestRequest {
    pub target: String,
    pub axiom_whitelist: Vec<AxiomSpec>,
    pub public_env_root: Digest32,
}

/// The host's claim of which declarations are public, with the proofs the guest checks.
/// Keys are structured name keys ([`EnvLeaf::key`]); one entry per declaration name.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PublicWitness {
    pub leaf_count: u64,
    pub public: Vec<(Vec<u8>, MembershipProof)>,
    pub private: Vec<(Vec<u8>, NonMembershipProof)>,
}

/// The committed public values.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PublicStatement {
    pub format_version: u32,
    pub checker_id: Digest32,
    pub lean_export_format: String,
    pub target: String,
    pub statement_digest: Digest32,
    pub public_env_root: Digest32,
    pub axiom_whitelist_digest: Digest32,
}

impl PublicStatement {
    /// This statement as a proof made in several parts commits it: the aggregator commits what
    /// the single run commits for the same theorem, under the split checker's identity.
    pub fn with_split_checker(mut self) -> Self {
        self.checker_id = checker_id_split();
        self
    }

    /// The statement a verifier expects, from the Challenge export alone. The verifier compares
    /// `expected(..).encode()` with the committed bytes for equality. Refuses a Challenge whose
    /// statement closure uses an axiom outside the whitelist.
    #[cfg(feature = "host")]
    pub fn expected(
        challenge_export: &[u8],
        target: &str,
        public_env_root: Digest32,
        whitelist: &[AxiomSpec],
    ) -> Result<Self, Error> {
        let format = export_format_version(challenge_export)?;
        if format != LEAN_EXPORT_FORMAT {
            return Err(Error::Policy(format!(
                "export format {format}, expected {LEAN_EXPORT_FORMAT}"
            )));
        }
        if whitelist.iter().any(|a| a.name == NEVER_ADMITTED) {
            return Err(Error::Policy("sorryAx in the whitelist".into()));
        }
        let ef = parse_export(challenge_export)?;
        let a = canon::Analysis::new(&ef)?;
        let (statement_digest, axioms) = a.statement(target)?;
        let never = name_key_of_str(NEVER_ADMITTED);
        for i in axioms {
            if a.keys[i] == never {
                return Err(Error::Policy("the statement uses sorryAx".into()));
            }
            if !whitelist.iter().any(|w| w.digest == a.decl_digests[i]) {
                return Err(Error::Policy(format!(
                    "the statement uses axiom {} outside the whitelist",
                    a.names[i]
                )));
            }
        }
        Ok(Self {
            format_version: FORMAT_VERSION,
            checker_id: checker_id(),
            lean_export_format: LEAN_EXPORT_FORMAT.to_string(),
            target: target.to_string(),
            statement_digest,
            public_env_root,
            axiom_whitelist_digest: axiom_whitelist_digest(whitelist),
        })
    }

    /// The committed bytes, and the only place their layout is written down: the fields in
    /// order, integers little-endian, strings as a `u32` length and UTF-8, no padding.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.format_version.to_le_bytes());
        out.extend_from_slice(&self.checker_id);
        put_str(&mut out, &self.lean_export_format);
        put_str(&mut out, &self.target);
        out.extend_from_slice(&self.statement_digest);
        out.extend_from_slice(&self.public_env_root);
        out.extend_from_slice(&self.axiom_whitelist_digest);
        out
    }

    pub fn decode(b: &[u8]) -> Result<Self, Error> {
        let mut r = Reader { b, pos: 0 };
        let format_version = u32::from_le_bytes(r.take(4)?.try_into().unwrap());
        if format_version != FORMAT_VERSION {
            return Err(Error::Decode(format!(
                "unknown format_version {format_version}"
            )));
        }
        let checker_id = r.digest()?;
        let lean_export_format = r.string()?;
        let target = r.string()?;
        let statement_digest = r.digest()?;
        let public_env_root = r.digest()?;
        let axiom_whitelist_digest = r.digest()?;
        if r.pos != b.len() {
            return Err(Error::Decode("trailing bytes".into()));
        }
        Ok(Self {
            format_version,
            checker_id,
            lean_export_format,
            target,
            statement_digest,
            public_env_root,
            axiom_whitelist_digest,
        })
    }
}

pub(crate) fn put_str(out: &mut Vec<u8>, s: &str) {
    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

pub(crate) struct Reader<'a> {
    pub(crate) b: &'a [u8],
    pub(crate) pos: usize,
}

impl<'a> Reader<'a> {
    pub(crate) fn take(&mut self, n: usize) -> Result<&'a [u8], Error> {
        let end = self.pos.checked_add(n).filter(|&e| e <= self.b.len());
        let end = end.ok_or_else(|| Error::Decode("truncated".into()))?;
        let s = &self.b[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    pub(crate) fn digest(&mut self) -> Result<Digest32, Error> {
        Ok(self.take(32)?.try_into().unwrap())
    }
    pub(crate) fn digest_ref(&mut self) -> Result<&'a Digest32, Error> {
        Ok(self.take(32)?.try_into().unwrap())
    }
    pub(crate) fn u32(&mut self) -> Result<u32, Error> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    pub(crate) fn u64(&mut self) -> Result<u64, Error> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    pub(crate) fn flag(&mut self) -> Result<bool, Error> {
        match self.take(1)?[0] {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Error::Decode("bad flag byte".into())),
        }
    }
    pub(crate) fn byte_slice(&mut self) -> Result<&'a [u8], Error> {
        let n = self.u32()? as usize;
        self.take(n)
    }
    pub(crate) fn bytes(&mut self) -> Result<Vec<u8>, Error> {
        Ok(self.byte_slice()?.to_vec())
    }
    pub(crate) fn string(&mut self) -> Result<String, Error> {
        let n = u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize;
        String::from_utf8(self.take(n)?.to_vec())
            .map_err(|_| Error::Decode("non-utf8 string".into()))
    }
    /// The number of entries that follow. Every entry takes at least one byte, so a count past
    /// the remaining input is refused before anything is allocated for it.
    pub(crate) fn count(&mut self) -> Result<usize, Error> {
        let n = self.u32()? as usize;
        if n > self.b.len() - self.pos {
            return Err(Error::Decode("count past end".into()));
        }
        Ok(n)
    }
    pub(crate) fn path(&mut self) -> Result<MembershipProof, Error> {
        let index = self.u64()?;
        let n = self.count()?;
        let siblings = (0..n).map(|_| self.digest()).collect::<Result<_, _>>()?;
        Ok(MembershipProof { index, siblings })
    }
    pub(crate) fn neighbor(&mut self) -> Result<Option<NeighborProof>, Error> {
        if !self.flag()? {
            return Ok(None);
        }
        let key = self.bytes()?;
        let digest = self.digest()?;
        let axioms_ok = self.flag()?;
        Ok(Some(NeighborProof {
            key,
            digest,
            axioms_ok,
            proof: self.path()?,
        }))
    }
}

/// The guest input as the four elements the guest reads with `read_vec`, in order: salt, request,
/// export (binary, see [`encode_export`]), witness (see [`encode_witness`]). The host pushes each with `Stdin::write_bytes`.
#[cfg(feature = "host")]
pub fn guest_input_elements(
    salt: &[u8; 32],
    request: &GuestRequest,
    export_ndjson: &[u8],
    witness: &PublicWitness,
) -> Result<Vec<Vec<u8>>, Error> {
    Ok(vec![
        salt.to_vec(),
        bincode::serialize(request).expect("request serializes"),
        encode_export(export_ndjson)?,
        encode_witness(witness),
    ])
}

/// A leaf's input as the four elements the leaf guest reads with `read_vec`, in order: salt,
/// request, export (binary), witness (see [`encode_leaf_witness`]).
#[cfg(feature = "host")]
pub fn leaf_input_elements(
    salt: &[u8; 32],
    request: &GuestRequest,
    export_ndjson: &[u8],
    witness: &LeafWitness,
) -> Result<Vec<Vec<u8>>, Error> {
    Ok(vec![
        salt.to_vec(),
        bincode::serialize(request).expect("request serializes"),
        encode_export(export_ndjson)?,
        encode_leaf_witness(witness),
    ])
}

/// The pieces of the witness encodings, host side: little-endian integers, `u32` counts and
/// lengths, digests as raw bytes.
#[cfg(feature = "host")]
pub(crate) mod wire {
    use crate::{MembershipProof, NeighborProof};

    pub(crate) fn count(out: &mut Vec<u8>, n: usize) {
        out.extend_from_slice(&(n as u32).to_le_bytes());
    }
    pub(crate) fn bytes(out: &mut Vec<u8>, b: &[u8]) {
        count(out, b.len());
        out.extend_from_slice(b);
    }
    pub(crate) fn path(out: &mut Vec<u8>, p: &MembershipProof) {
        out.extend_from_slice(&p.index.to_le_bytes());
        count(out, p.siblings.len());
        p.siblings.iter().for_each(|s| out.extend_from_slice(s));
    }
    pub(crate) fn neighbor(out: &mut Vec<u8>, n: &Option<NeighborProof>) {
        let Some(n) = n else { return out.push(0) };
        out.push(1);
        bytes(out, &n.key);
        out.extend_from_slice(&n.digest);
        out.push(n.axioms_ok as u8);
        path(out, &n.proof);
    }
}

/// Reads the encoding `bincode::serialize` writes and refuses input with bytes left over, so a
/// request has one encoding, as the witness and the committed statement do.
pub fn decode_request(b: &[u8]) -> Result<GuestRequest, Error> {
    use bincode::Options;
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .reject_trailing_bytes()
        .deserialize(b)
        .map_err(|e| Error::Decode(format!("request: {e}")))
}

pub(crate) const WITNESS_MAGIC: &[u8; 4] = b"PLW\x01";

/// The witness as the guest reads it: little-endian integers, `u32` lengths, digests as raw bytes.
/// Far cheaper to decode in the guest than bincode, which reads a digest byte by byte.
#[cfg(feature = "host")]
pub fn encode_witness(w: &PublicWitness) -> Vec<u8> {
    fn bytes(out: &mut Vec<u8>, b: &[u8]) {
        out.extend_from_slice(&(b.len() as u32).to_le_bytes());
        out.extend_from_slice(b);
    }
    fn path(out: &mut Vec<u8>, p: &MembershipProof) {
        out.extend_from_slice(&p.index.to_le_bytes());
        out.extend_from_slice(&(p.siblings.len() as u32).to_le_bytes());
        p.siblings.iter().for_each(|s| out.extend_from_slice(s));
    }
    fn neighbor(out: &mut Vec<u8>, n: &Option<NeighborProof>) {
        let Some(n) = n else { return out.push(0) };
        out.push(1);
        bytes(out, &n.key);
        out.extend_from_slice(&n.digest);
        out.push(n.axioms_ok as u8);
        path(out, &n.proof);
    }
    let mut out = WITNESS_MAGIC.to_vec();
    out.extend_from_slice(&w.leaf_count.to_le_bytes());
    out.extend_from_slice(&(w.public.len() as u32).to_le_bytes());
    for (k, p) in &w.public {
        bytes(&mut out, k);
        path(&mut out, p);
    }
    out.extend_from_slice(&(w.private.len() as u32).to_le_bytes());
    for (k, p) in &w.private {
        bytes(&mut out, k);
        neighbor(&mut out, &p.left);
        neighbor(&mut out, &p.right);
    }
    out
}

pub fn decode_witness(b: &[u8]) -> Result<PublicWitness, Error> {
    let mut r = Reader { b, pos: 0 };
    if r.take(4)? != WITNESS_MAGIC {
        return Err(Error::Decode("witness: bad magic".into()));
    }
    // Every entry takes at least one byte, so a count past the remaining input is refused before
    // anything is allocated for it.
    fn count(r: &mut Reader<'_>) -> Result<usize, Error> {
        let n = r.u32()? as usize;
        if n > r.b.len() - r.pos {
            return Err(Error::Decode("witness: count past end".into()));
        }
        Ok(n)
    }
    fn path(r: &mut Reader<'_>) -> Result<MembershipProof, Error> {
        let index = r.u64()?;
        let n = count(r)?;
        let siblings = (0..n).map(|_| r.digest()).collect::<Result<_, _>>()?;
        Ok(MembershipProof { index, siblings })
    }
    fn neighbor(r: &mut Reader<'_>) -> Result<Option<NeighborProof>, Error> {
        if !r.flag()? {
            return Ok(None);
        }
        let key = r.bytes()?;
        let digest = r.digest()?;
        let axioms_ok = r.flag()?;
        Ok(Some(NeighborProof {
            key,
            digest,
            axioms_ok,
            proof: path(r)?,
        }))
    }
    let leaf_count = r.u64()?;
    let n = count(&mut r)?;
    let mut public = Vec::with_capacity(n);
    for _ in 0..n {
        public.push((r.bytes()?, path(&mut r)?));
    }
    let n = count(&mut r)?;
    let mut private = Vec::with_capacity(n);
    for _ in 0..n {
        let key = r.bytes()?;
        private.push((
            key,
            NonMembershipProof {
                left: neighbor(&mut r)?,
                right: neighbor(&mut r)?,
            },
        ));
    }
    if r.pos != b.len() {
        return Err(Error::Decode("witness: trailing bytes".into()));
    }
    Ok(PublicWitness {
        leaf_count,
        public,
        private,
    })
}

/// [`guest_input_elements`] when the binary export has already been encoded during pruning.
#[cfg(feature = "host")]
pub fn guest_input_elements_with_binary(
    salt: &[u8; 32],
    request: &GuestRequest,
    export_bin: Vec<u8>,
    witness: &PublicWitness,
) -> Vec<Vec<u8>> {
    vec![
        salt.to_vec(),
        bincode::serialize(request).expect("request serializes"),
        export_bin,
        encode_witness(witness),
    ]
}

#[cfg(feature = "host")]
static HOST_THREADS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Configure the maximum worker thread count used by host-side parallel helpers in this crate.
#[cfg(feature = "host")]
pub fn set_host_threads(threads: usize) {
    HOST_THREADS.store(threads, std::sync::atomic::Ordering::Relaxed);
}

#[cfg(feature = "host")]
pub(crate) fn host_threads() -> usize {
    let set = HOST_THREADS.load(std::sync::atomic::Ordering::Relaxed);
    if set > 0 {
        return set;
    }
    if let Some(n) = std::env::var("RAYON_NUM_THREADS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&n| n > 0)
    {
        return n;
    }
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

/// Process `items` in deterministic order across scoped host threads when large enough.
/// Every chunk (except possibly a final short slice when `items.len()` is not a multiple of
/// `align`) has length a multiple of `align` and at least `min_chunk`.
#[cfg(feature = "host")]
pub(crate) fn par_chunks<T: Sync, R: Send>(
    items: &[T],
    min_chunk: usize,
    align: usize,
    f: impl Fn(usize, &[T]) -> R + Sync,
) -> Vec<R> {
    let align = align.max(1);
    let min_chunk = min_chunk.max(align).next_multiple_of(align);
    let threads = host_threads();
    if items.len() <= min_chunk || threads <= 1 {
        return vec![f(0, items)];
    }
    let chunk_len = items
        .len()
        .div_ceil(threads)
        .max(min_chunk)
        .next_multiple_of(align);
    if items.len() <= chunk_len {
        return vec![f(0, items)];
    }
    let f_ref = &f;
    std::thread::scope(|scope| {
        let handles: Vec<_> = items
            .chunks(chunk_len)
            .enumerate()
            .map(|(ci, chunk)| {
                let base = ci * chunk_len;
                scope.spawn(move || f_ref(base, chunk))
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("host worker thread panicked"))
            .collect()
    })
}

#[cfg(all(test, feature = "host"))]
mod legacy;
#[cfg(test)]
mod tests;
