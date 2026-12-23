//! `pico-lean verify` uses the verifier's own Challenge project and guest id, plus a trusted
//! verifying key for Groth16. Recompute the expected bytes locally from the Challenge export
//! and public environment, then compare them byte for byte with the authenticated output.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

use crate::{
    groth16, layout, public,
    stmt::{self, PublicStatement},
    vkey::{normalize_vkey, vkey_of_bundle},
};

pub struct VerifyArgs {
    pub public_dir: PathBuf,
    pub challenge: PathBuf,
    pub project: Option<PathBuf>,
    pub vkey: String,
    pub groth16_vk: Option<PathBuf>,
    pub theorem: String,
    pub env_args: crate::public::EnvArgs,
    /// The 32-byte challenge this verifier gave the prover; `None` expects zeros (replayable).
    pub verifier_challenge: Option<[u8; 32]>,
}

/// A verified proof: what it commits, and the target's type as pretty-printed from the
/// verifier's own challenge export.
pub struct Verified {
    pub statement: PublicStatement,
    pub target_type: String,
}

/// Why verification failed; each kind has its own exit code.
#[derive(Debug)]
pub enum Failure {
    /// Missing/unreadable input, or the local Lean side failed. Exit 1.
    Input(anyhow::Error),
    /// The bundle names another guest program. Exit 3.
    VkeyMismatch { expected: String, found: String },
    /// The proof or its binding to the public inputs is invalid. Exit 4.
    ProofRejected(String),
    /// The proof is valid but states something other than what this verifier expects. Exit 5.
    StatementMismatch(Vec<FieldDiff>),
}

#[derive(Debug, PartialEq, Eq)]
pub struct FieldDiff {
    pub field: &'static str,
    pub expected: String,
    pub found: String,
}

impl Failure {
    pub fn exit_code(&self) -> u8 {
        match self {
            Failure::Input(_) => 1,
            Failure::VkeyMismatch { .. } => 3,
            Failure::ProofRejected(_) => 4,
            Failure::StatementMismatch(_) => 5,
        }
    }
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Failure::Input(e) => write!(f, "cannot verify: {e:#}"),
            Failure::VkeyMismatch { expected, found } => write!(
                f,
                "REJECTED: the proof is for guest program {found}, not the expected {expected}"
            ),
            Failure::ProofRejected(e) => write!(f, "REJECTED: the proof is invalid: {e}"),
            Failure::StatementMismatch(diffs) => {
                write!(
                    f,
                    "REJECTED: the proof is valid but proves a different statement:"
                )?;
                // Escaped: `found` is chosen by the prover and must not forge terminal lines.
                for d in diffs {
                    write!(
                        f,
                        "\n  {}: expected {}, proof has {}",
                        d.field,
                        printable(&d.expected),
                        printable(&d.found)
                    )?;
                }
                Ok(())
            }
        }
    }
}

impl<E: Into<anyhow::Error>> From<E> for Failure {
    fn from(e: E) -> Self {
        Failure::Input(e.into())
    }
}

/// Field-by-field differences, for the error message only: acceptance is byte equality.
fn diff(expected: &PublicStatement, found: &PublicStatement) -> Vec<FieldDiff> {
    let mut out = Vec::new();
    let mut cmp = |field, e: String, f: String| {
        if e != f {
            out.push(FieldDiff {
                field,
                expected: e,
                found: f,
            });
        }
    };
    cmp(
        "format_version",
        expected.format_version.to_string(),
        found.format_version.to_string(),
    );
    cmp(
        "checker_id",
        stmt::hex32(&expected.checker_id),
        stmt::hex32(&found.checker_id),
    );
    cmp(
        "lean_export_format",
        expected.lean_export_format.clone(),
        found.lean_export_format.clone(),
    );
    cmp("target", expected.target.clone(), found.target.clone());
    cmp(
        "statement_digest",
        stmt::hex32(&expected.statement_digest),
        stmt::hex32(&found.statement_digest),
    );
    cmp(
        "public_env_root",
        stmt::hex32(&expected.public_env_root),
        stmt::hex32(&found.public_env_root),
    );
    cmp(
        "verifier_challenge",
        stmt::hex32(&expected.verifier_challenge),
        stmt::hex32(&found.verifier_challenge),
    );
    cmp(
        "axiom_whitelist_digest",
        stmt::hex32(&expected.axiom_whitelist_digest),
        stmt::hex32(&found.axiom_whitelist_digest),
    );
    out
}

/// `s` with control characters escaped, other characters (e.g. a primed Lean name) unchanged.
fn printable(s: &str) -> String {
    s.chars()
        .map(|c| {
            if c.is_control() {
                c.escape_default().to_string()
            } else {
                c.to_string()
            }
        })
        .collect()
}

fn undecodable(e: impl std::fmt::Display) -> Vec<FieldDiff> {
    vec![FieldDiff {
        field: "committed bytes",
        expected: "a PublicStatement".into(),
        found: format!("undecodable ({e})"),
    }]
}

/// Accept iff `committed` is exactly the encoding of `expected`.
pub fn judge(expected: &PublicStatement, committed: &[u8]) -> Result<(), Failure> {
    if committed == expected.encode() {
        return Ok(());
    }
    let diffs = match PublicStatement::decode(committed) {
        Ok(found) => {
            let d = diff(expected, &found);
            if d.is_empty() {
                vec![FieldDiff {
                    field: "encoding",
                    expected: "canonical".into(),
                    found: "non-canonical".into(),
                }]
            } else {
                d
            }
        }
        Err(e) => undecodable(e),
    };
    Err(Failure::StatementMismatch(diffs))
}

/// Upper bound on any file read from the prover's `public/` (a COMPRESS proof is about 250 KB).
const MAX_PUBLIC_FILE: u64 = 256 << 20;

/// Reads a prover-supplied file: a regular file (a link to one is fine) of bounded size, so a link
/// to a device or a FIFO cannot hang or exhaust the verifier. The type is checked on the opened
/// file, so swapping the path afterwards changes nothing; opening never blocks.
fn read(dir: &Path, name: &str) -> Result<Vec<u8>> {
    use std::{io::Read, os::unix::fs::OpenOptionsExt};
    let p = dir.join(name);
    let file = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NONBLOCK | libc::O_NOCTTY)
        .open(&p)
        .with_context(|| format!("missing `{}`", p.display()))?;
    let meta = file
        .metadata()
        .with_context(|| format!("cannot read `{}`", p.display()))?;
    anyhow::ensure!(meta.is_file(), "`{}` is not a regular file", p.display());
    let too_big = || {
        anyhow::anyhow!(
            "`{}` is larger than {} MiB",
            p.display(),
            MAX_PUBLIC_FILE >> 20
        )
    };
    if meta.len() > MAX_PUBLIC_FILE {
        return Err(too_big());
    }
    let mut b = Vec::new();
    file.take(MAX_PUBLIC_FILE + 1)
        .read_to_end(&mut b)
        .with_context(|| format!("cannot read `{}`", p.display()))?;
    if b.len() as u64 > MAX_PUBLIC_FILE {
        return Err(too_big());
    }
    Ok(b)
}

fn verify_compress(dir: &Path, expected_vkey: String, committed: &[u8]) -> Result<(), Failure> {
    let envelope = read(dir, layout::PROOF)?;
    let bundle = read(dir, layout::BUNDLE)?;
    // The bundle's vm_vk is the prover's, so it is held to --vkey here.
    let found_vkey = vkey_of_bundle(&bundle).map_err(|e| Failure::ProofRejected(e.to_string()))?;
    if found_vkey != expected_vkey {
        return Err(Failure::VkeyMismatch {
            expected: expected_vkey,
            found: found_vkey,
        });
    }
    pico_verifier::verify_compress(&bundle, &envelope, committed)
        .map_err(|e| Failure::ProofRejected(e.to_string()))
}

pub fn run(a: VerifyArgs) -> Result<Verified, Failure> {
    let expected_vkey = normalize_vkey(&a.vkey)?;
    let committed = read(&a.public_dir, layout::COMMITTED)?;
    if let Some(vk) = &a.groth16_vk {
        let proof = read(&a.public_dir, layout::GROTH16_PROOF)?;
        groth16::verify(&a.public_dir, vk, &proof, &expected_vkey, &committed)?;
    } else {
        verify_compress(&a.public_dir, expected_vkey, &committed)?;
    }

    // The target is the verifier's choice, never the prover's.
    let target = a.theorem;
    let e = public::expectation(
        &a.challenge,
        a.project.as_deref(),
        &target,
        &a.env_args,
        a.verifier_challenge.unwrap_or_default(),
    )?;
    let target_type = crate::pretty::target_type(&e.challenge_export, &target)?;
    let expected = Verified {
        statement: e.statement,
        target_type,
    };
    judge(&expected.statement, &committed)?;
    Ok(expected)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn st() -> PublicStatement {
        PublicStatement {
            format_version: stmt::FORMAT_VERSION,
            checker_id: [1; 32],
            lean_export_format: "3.1.0".into(),
            target: "Foo.my_add_comm".into(),
            statement_digest: [2; 32],
            public_env_root: [3; 32],
            axiom_whitelist_digest: [4; 32],
            verifier_challenge: [5; 32],
        }
    }

    #[test]
    fn exact_bytes_accepted() {
        judge(&st(), &st().encode()).unwrap();
    }

    #[test]
    fn every_field_is_checked() {
        type Mutation = Box<dyn Fn(&mut PublicStatement)>;
        let muts: Vec<(&str, Mutation)> = vec![
            ("checker_id", Box::new(|s| s.checker_id[0] ^= 1)),
            (
                "lean_export_format",
                Box::new(|s| s.lean_export_format = "3.1.1".into()),
            ),
            ("target", Box::new(|s| s.target = "Foo.other".into())),
            (
                "statement_digest",
                Box::new(|s| s.statement_digest[31] ^= 1),
            ),
            ("public_env_root", Box::new(|s| s.public_env_root[0] ^= 1)),
            (
                "verifier_challenge",
                Box::new(|s| s.verifier_challenge[2] ^= 1),
            ),
            (
                "axiom_whitelist_digest",
                Box::new(|s| s.axiom_whitelist_digest[5] ^= 1),
            ),
        ];
        for (field, m) in muts {
            let mut found = st();
            m(&mut found);
            match judge(&st(), &found.encode()) {
                Err(Failure::StatementMismatch(d)) => {
                    assert_eq!(d.len(), 1, "{field}");
                    assert_eq!(d[0].field, field);
                }
                other => panic!("{field}: {other:?}"),
            }
        }
    }

    #[test]
    fn garbage_and_trailing_bytes_rejected() {
        assert!(matches!(
            judge(&st(), b"junk"),
            Err(Failure::StatementMismatch(_))
        ));
        let mut b = st().encode();
        b.push(0);
        assert!(matches!(
            judge(&st(), &b),
            Err(Failure::StatementMismatch(_))
        ));
    }

    #[test]
    fn prover_strings_are_escaped() {
        let mut found = st();
        found.target = "x'\nVERIFIED: \x1b[2J".into();
        let msg = judge(&st(), &found.encode()).unwrap_err().to_string();
        assert!(
            !msg.contains("\nVERIFIED") && !msg.contains('\x1b') && msg.contains("x'\\n"),
            "{msg}"
        );
    }

    #[test]
    fn exit_codes_are_distinct() {
        let codes = [
            Failure::Input(anyhow::anyhow!("x")).exit_code(),
            Failure::VkeyMismatch {
                expected: String::new(),
                found: String::new(),
            }
            .exit_code(),
            Failure::ProofRejected(String::new()).exit_code(),
            Failure::StatementMismatch(vec![]).exit_code(),
        ];
        assert_eq!(codes, [1, 3, 4, 5]);
    }

    #[test]
    fn public_files_must_be_bounded_regular_files() {
        let d = tempfile::tempdir().unwrap();
        std::fs::create_dir(d.path().join("dir")).unwrap();
        assert!(read(d.path(), "dir").is_err());
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("/dev/zero", d.path().join("zero")).unwrap();
            assert!(read(d.path(), "zero").is_err());
        }
        let big = std::fs::File::create(d.path().join("big")).unwrap();
        big.set_len(MAX_PUBLIC_FILE + 1).unwrap();
        assert!(read(d.path(), "big").is_err());
        // A FIFO with no writer: refused without blocking on open.
        let fifo = std::ffi::CString::new(d.path().join("fifo").to_str().unwrap()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
        assert!(read(d.path(), "fifo").is_err());
        std::fs::write(d.path().join("ok"), b"x").unwrap();
        assert_eq!(read(d.path(), "ok").unwrap(), b"x");
    }

    #[test]
    fn missing_public_file_is_input_failure() {
        let d = tempfile::tempdir().unwrap();
        let r = run(VerifyArgs {
            public_dir: d.path().into(),
            challenge: d.path().join("C.lean"),
            project: None,
            vkey: "00".repeat(32),
            groth16_vk: None,
            theorem: "Foo.t".into(),
            env_args: Default::default(),
            verifier_challenge: None,
        });
        assert!(matches!(r, Err(Failure::Input(_))));
    }
}
