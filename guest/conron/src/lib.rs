//! con-ron as a second Lean kernel checker, beside nanoda.
//!
//! [`check_export_binary_both`] is what the `both` guest runs: con-ron checks every private
//! declaration and every `Quot` record, then `pico_lean_statement::check_export_binary` runs
//! unchanged (witness, policy, statement digest, nanoda). A statement is committed only if both
//! accept, and it carries [`checker_id_both`].
//!
//! con-ron (github.com/leanprover/con-ron) is a Rust port of the con-leche checker. Its crate
//! `con-ron-core` is a dependency pinned to one commit of it, unmodified. Its theorems are about its
//! own binary checking every record of a file; they do not cover this use, which loads public
//! declarations without checking them and feeds it from the binary export. See ARCHITECTURE.md.

pub mod driver;
pub mod frontend;

use pico_lean_statement::{
    check_export_binary, DetSet, Digest32, GuestRequest, PublicStatement, PublicWitness,
};
use sha2::{Digest, Sha256};

/// The con-ron revision `Cargo.toml` pins `con-ron-core` to.
pub const CONRON_COMMIT: &str = "204009c7a601a060ccbbfb5c823013f36bf48591";
/// This crate's way of feeding and driving con-ron. A change to what it accepts changes this.
pub const BINDING_VERSION: &str = "pico-lean-conron 0.2.0";

/// The checker id a `both` proof commits: nanoda's id, the con-ron revision and this binding.
pub fn checker_id_both() -> Digest32 {
    let mut h = Sha256::new();
    h.update(b"pico-lean/checker-both/v1\0");
    h.update(pico_lean_statement::checker_id());
    h.update(CONRON_COMMIT.as_bytes());
    h.update(b"\0");
    h.update(BINDING_VERSION.as_bytes());
    h.finalize().into()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The witness names a declaration twice, so there is no private set to check.
    Witness(String),
    /// con-ron refused: a declaration it rejects or declines, or an export it cannot read.
    Conron(String),
    /// The unchanged check of the default guest refused (witness, policy or statement).
    Statement(pico_lean_statement::Error),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Witness(s) => write!(f, "witness: {s}"),
            Error::Conron(s) => write!(f, "con-ron: {s}"),
            Error::Statement(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for Error {}

/// The check of the `both` guest; on success, the statement to commit.
///
/// con-ron runs first, on the names the witness calls private and on every `Quot` record. The
/// private set is the prover's claim at this point. `check_export_binary` then holds it to the
/// export: every declaration has exactly one witness entry, a unit is public only with a Merkle
/// proof and private only with a non-membership proof. So when both succeed, con-ron has checked
/// every declaration nanoda checked. Running con-ron first also means its refusals depend
/// neither on the staging rule nor on nanoda.
pub fn check_export_binary_both(
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &PublicWitness,
) -> Result<PublicStatement, Error> {
    let mut public: DetSet<&[u8]> = DetSet::default();
    let mut private: DetSet<&[u8]> = DetSet::default();
    for (k, _) in &witness.public {
        if !public.insert(k.as_slice()) {
            return Err(Error::Witness("duplicate public entry".into()));
        }
    }
    for (k, _) in &witness.private {
        if public.contains(k.as_slice()) {
            return Err(Error::Witness("a name is both public and private".into()));
        }
        if !private.insert(k.as_slice()) {
            return Err(Error::Witness("duplicate private entry".into()));
        }
    }
    // con-ron's memory is released when this returns, before nanoda starts.
    driver::check_private(export_bin, &public, &private).map_err(Error::Conron)?;
    let mut statement =
        check_export_binary(request, export_bin, witness).map_err(Error::Statement)?;
    statement.checker_id = checker_id_both();
    Ok(statement)
}

/// [`check_export_binary_both`] on the binary encoding of an NDJSON export.
#[cfg(feature = "host")]
pub fn check_export_both(
    request: &GuestRequest,
    export_ndjson: &[u8],
    witness: &PublicWitness,
) -> Result<PublicStatement, Error> {
    let bin = pico_lean_statement::encode_export(export_ndjson).map_err(Error::Statement)?;
    check_export_binary_both(request, &bin, witness)
}
