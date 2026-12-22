//! What a pico-lean proof states, and how the guest and the verifier compute it the same way.
//!
//! Both sides parse Lean exports with the same `nanoda_lib` parser and hash the parsed
//! declarations with [`canon`], so a field the checker uses is a field the digest binds.

pub mod canon;
pub mod checker;
pub mod merkle;
pub mod pubenv;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub use canon::{
    axiom_whitelist_digest, axiom_whitelist_from, default_axiom_whitelist, export_format_version,
    name_key_of_str, parse_export, statement_digest,
};
pub use checker::{build_witness, check_export};
pub use merkle::{EnvLeaf, MembershipProof, NeighborProof, NonMembershipProof, PublicEnvTree};

/// Deterministic hash collections (no `RandomState`, which needs an entropy source the guest
/// does not have).
pub type DetMap<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<std::collections::hash_map::DefaultHasher>>;
pub type DetSet<K> = std::collections::HashSet<K, std::hash::BuildHasherDefault<std::collections::hash_map::DefaultHasher>>;

pub const FORMAT_VERSION: u32 = 1;

/// The checker the guest runs: nanoda_lib at this commit, with `vendor/PATCHES.md` applied, and
/// this guest version. Changing either changes `checker_id`.
pub const NANODA_COMMIT: &str = "7aa17cf6d5aca6a298db935f5a317076db2d1e25";
pub const NANODA_PATCH: &str = "pub-inductive-fields-v1";
pub const GUEST_VERSION: &str = "pico-lean-guest 0.1.1";

/// The axioms admitted by default; `sorryAx` is never admitted, whatever the whitelist says.
pub const DEFAULT_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
pub const NEVER_ADMITTED: &str = "sorryAx";

/// The only export format the guest accepts; committed as a constant, not as the prover's claim.
pub const LEAN_EXPORT_FORMAT: &str = "3.1.0";

/// Names nanoda's kernel extensions treat specially (its `NameCache`), plus `Eq`/`Eq.refl`.
/// A private declaration may never take one of these names, and the public environment must
/// declare them all.
pub const KERNEL_NAMES: [&str; 33] = [
    "eagerReduce", "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "String", "String.ofList", "Nat",
    "Nat.zero", "Nat.succ", "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.mod", "Nat.div",
    "Nat.beq", "Nat.ble", "Nat.gcd", "Nat.xor", "Nat.land", "Nat.lor", "Nat.shiftLeft",
    "Nat.shiftRight", "Bool.true", "Bool.false", "Char", "Char.ofNat", "List", "List.nil",
    "List.cons", "Eq", "Eq.refl",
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
    /// Chosen by the verifier and committed unchanged, so a proof is not replayable elsewhere.
    pub verifier_challenge: Digest32,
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
    pub verifier_challenge: Digest32,
}

impl PublicStatement {
    /// The statement a verifier expects, from the Challenge export alone. The verifier compares
    /// `expected(..).encode()` with the committed bytes for equality. Refuses a Challenge whose
    /// statement closure uses an axiom outside the whitelist.
    pub fn expected(
        challenge_export: &[u8],
        target: &str,
        public_env_root: Digest32,
        whitelist: &[AxiomSpec],
        verifier_challenge: Digest32,
    ) -> Result<Self, Error> {
        let format = export_format_version(challenge_export)?;
        if format != LEAN_EXPORT_FORMAT {
            return Err(Error::Policy(format!("export format {format}, expected {LEAN_EXPORT_FORMAT}")));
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
                return Err(Error::Policy(format!("the statement uses axiom {} outside the whitelist", a.names[i])));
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
            verifier_challenge,
        })
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.format_version.to_le_bytes());
        out.extend_from_slice(&self.checker_id);
        put_str(&mut out, &self.lean_export_format);
        put_str(&mut out, &self.target);
        out.extend_from_slice(&self.statement_digest);
        out.extend_from_slice(&self.public_env_root);
        out.extend_from_slice(&self.axiom_whitelist_digest);
        out.extend_from_slice(&self.verifier_challenge);
        out
    }

    pub fn decode(b: &[u8]) -> Result<Self, Error> {
        let mut r = Reader { b, pos: 0 };
        let format_version = u32::from_le_bytes(r.take(4)?.try_into().unwrap());
        if format_version != FORMAT_VERSION {
            return Err(Error::Decode(format!("unknown format_version {format_version}")));
        }
        let checker_id = r.digest()?;
        let lean_export_format = r.string()?;
        let target = r.string()?;
        let statement_digest = r.digest()?;
        let public_env_root = r.digest()?;
        let axiom_whitelist_digest = r.digest()?;
        let verifier_challenge = r.digest()?;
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
            verifier_challenge,
        })
    }
}

fn put_str(out: &mut Vec<u8>, s: &str) {
    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

struct Reader<'a> {
    b: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], Error> {
        let end = self.pos.checked_add(n).filter(|&e| e <= self.b.len());
        let end = end.ok_or_else(|| Error::Decode("truncated".into()))?;
        let s = &self.b[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    fn digest(&mut self) -> Result<Digest32, Error> {
        Ok(self.take(32)?.try_into().unwrap())
    }
    fn string(&mut self) -> Result<String, Error> {
        let n = u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize;
        String::from_utf8(self.take(n)?.to_vec()).map_err(|_| Error::Decode("non-utf8 string".into()))
    }
}

/// The guest input as the four elements the guest reads with `read_vec`, in order: salt, request,
/// export, witness. The host pushes each with `Stdin::write_bytes`.
pub fn guest_input_elements(
    salt: &[u8; 32],
    request: &GuestRequest,
    export_ndjson: &[u8],
    witness: &PublicWitness,
) -> Vec<Vec<u8>> {
    vec![
        salt.to_vec(),
        bincode::serialize(request).expect("request serializes"),
        export_ndjson.to_vec(),
        bincode::serialize(witness).expect("witness serializes"),
    ]
}

pub fn decode_request(b: &[u8]) -> Result<GuestRequest, Error> {
    bincode::deserialize(b).map_err(|e| Error::Decode(format!("request: {e}")))
}

pub fn decode_witness(b: &[u8]) -> Result<PublicWitness, Error> {
    bincode::deserialize(b).map_err(|e| Error::Decode(format!("witness: {e}")))
}

#[cfg(test)]
mod tests;
