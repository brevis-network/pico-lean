//! `pico-lean verify` uses the verifier's own Challenge project and guest id, plus a trusted
//! verifying key for Groth16 or PLONK. Recompute the expected bytes locally from the Challenge export
//! and public environment, then compare them byte for byte with the authenticated output.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

use crate::{
    checker::Checker,
    layout, public,
    stmt::{self, PublicStatement},
    vkey::{normalize_vkey, vkey_of_bundle},
    wrap,
};

pub struct VerifyArgs {
    pub public_dir: PathBuf,
    pub challenge: PathBuf,
    pub project: Option<PathBuf>,
    /// The program ids the verifier accepts: the proof must name one of them.
    pub vkeys: Vec<String>,
    /// Require a gnark proof of this system under this trusted key; `None` expects COMPRESS.
    pub wrap: Option<wrap::Trust>,
    pub theorem: String,
    /// The checker this verifier expects the guest to have run.
    pub checker: Checker,
    pub env_args: crate::public::EnvArgs,
}

/// A verified proof: what it commits, and the target's type as pretty-printed from the
/// verifier's own challenge export.
pub struct Verified {
    pub statement: PublicStatement,
    pub target_type: String,
    /// The program id the proof names: the one of the accepted ids it was checked under.
    pub vkey: String,
}

/// Why verification failed; each kind has its own exit code.
#[derive(Debug)]
pub enum Failure {
    /// Missing/unreadable input, or the local Lean side failed. Exit 1.
    Input(anyhow::Error),
    /// The proof is for another guest program: the COMPRESS bundle names it, or the Groth16 or
    /// PLONK proof verifies under the id of this build's other guest. Exit 3.
    VkeyMismatch {
        expected: String,
        found: String,
        shown_by: IdShownBy,
    },
    /// The proof or its binding to the public inputs is invalid. Exit 4.
    ProofRejected(String),
    /// The proof is valid but states something other than what this verifier expects. Exit 5.
    StatementMismatch(Vec<FieldDiff>),
}

/// How the program a refused proof is for became known.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IdShownBy {
    /// The prover's `bundle.bin` names it. Nothing has been verified at that point.
    Bundle,
    /// The Groth16 or PLONK proof verifies with that id as its public input.
    Wrap,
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
            Failure::VkeyMismatch {
                expected,
                found,
                shown_by,
            } => {
                write!(
                    f,
                    "REJECTED: the proof is for guest program {found}, not the expected {expected}"
                )?;
                // Which of this build's guests the two ids are, when they are any: the usual
                // cause is a proof made with one `--checker` and verified as the other.
                if let Some(c) = Checker::of_vkey(found) {
                    let how = match shown_by {
                        IdShownBy::Bundle => "the bundle names",
                        IdShownBy::Wrap => "the proof verifies under the id of",
                    };
                    write!(f, "\n  {how} this build's `--checker {}` guest", c.name())?;
                }
                if crate::vkey::aggregator_vkey() == Some(found.as_str()) {
                    let how = match shown_by {
                        IdShownBy::Bundle => "the bundle names",
                        IdShownBy::Wrap => "the proof verifies under the id of",
                    };
                    write!(
                        f,
                        "\n  {how} this build's aggregator (`pico-lean vkey --program agg`): \
                         the proof is made in several parts"
                    )?;
                }
                if let Some(c) = Checker::of_vkey(expected) {
                    write!(
                        f,
                        "\n  the expected id is this build's `--checker {}` guest",
                        c.name()
                    )?;
                }
                Ok(())
            }
            Failure::ProofRejected(e) => write!(f, "REJECTED: the proof is invalid: {e}"),
            Failure::StatementMismatch(diffs) => {
                // The checker's identity is no part of what was proved. A proof that differs
                // in it alone is of the theorem, the statement and the environment expected:
                // it was checked by a guest of another pico-lean version, whose id the
                // verifier pinned, or by this build's other checker.
                let checker_of = |d: &FieldDiff| {
                    Checker::ALL
                        .into_iter()
                        .find(|c| stmt::hex32(&c.checker_id()) == d.found)
                };
                let another_version = match &diffs[..] {
                    [d] if d.field == "checker_id" => Some(checker_of(d).is_none()),
                    _ => None,
                };
                f.write_str(match another_version {
                    Some(true) => {
                        "REJECTED: the proof is valid, but it was checked by another version of \
                         the checker than this pico-lean's:"
                    }
                    Some(false) => {
                        "REJECTED: the proof is valid, but it was checked by another checker \
                         than the one expected:"
                    }
                    None => "REJECTED: the proof is valid but proves a different statement:",
                })?;
                // Escaped: `found` is chosen by the prover and must not forge terminal lines.
                for d in diffs {
                    write!(
                        f,
                        "\n  {}: expected {}, proof has {}",
                        d.field,
                        printable(&d.expected),
                        printable(&d.found)
                    )?;
                    if d.field == "checker_id" {
                        if let Some(c) = checker_of(d) {
                            write!(
                                f,
                                "\n  the proof commits the checker id of `--checker {}`",
                                c.name()
                            )?;
                        }
                    }
                }
                if another_version == Some(true) {
                    write!(
                        f,
                        "\n  every other field is the one expected: the theorem, its statement \
                         and the public environment. Verify the proof with the pico-lean \
                         version it was made with"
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

/// Checks the COMPRESS proof under the one of `accepted` its bundle names, and returns that id.
fn verify_compress(dir: &Path, accepted: &[String], committed: &[u8]) -> Result<String, Failure> {
    let envelope = read(dir, layout::PROOF)?;
    let bundle = read(dir, layout::BUNDLE)?;
    // The bundle's vm_vk is the prover's, so it is held to --vkey here: the proof is checked
    // under the id it names only if the verifier listed that id.
    let found_vkey = vkey_of_bundle(&bundle).map_err(|e| Failure::ProofRejected(e.to_string()))?;
    if !accepted.contains(&found_vkey) {
        return Err(Failure::VkeyMismatch {
            expected: accepted.join(" or "),
            found: found_vkey,
            shown_by: IdShownBy::Bundle,
        });
    }
    pico_verifier::verify_compress(&bundle, &envelope, committed)
        .map_err(|e| Failure::ProofRejected(e.to_string()))?;
    Ok(found_vkey)
}

/// The program id is a public input of a Groth16 or PLONK proof, and nothing in the proof file
/// is trusted to say which program it is of (a Groth16 file carries a copy of the id's hash; a
/// PLONK file carries none). So the proof is checked under each id the verifier accepts: it can verify under one
/// of them only, and that one is the program the proof is of, as the id `bundle.bin` names is
/// for a COMPRESS proof. What the committed bytes must then say is decided in one place for
/// both ([`run`]). Returns the id the proof verified under.
fn verify_wrapped(
    dir: &Path,
    trust: &wrap::Trust,
    accepted: &[String],
    committed: &[u8],
) -> Result<String, Failure> {
    let proof = read(dir, trust.system().proof_file())?;
    if let Some(told) = trust.check_key(dir)? {
        eprintln!("{told}");
    }
    under_one_id(accepted, programs_of_this_build, |id| {
        trust.verify(dir, &proof, id, committed)
    })
}

/// The ids a verifier may pin for this build: the guest of each checker, and the aggregator of
/// a proof made in several parts.
fn programs_of_this_build() -> Vec<&'static str> {
    Checker::ALL
        .into_iter()
        .filter_map(Checker::embedded_vkey)
        .chain(crate::vkey::aggregator_vkey())
        .collect()
}

/// The one id of `accepted` under which `verifies` accepts.
///
/// The ids are tried in sorted order, each once, so neither the order of `--vkey` nor a value
/// given twice changes the answer or the message. A proof that verifies under none is refused,
/// and the refusal names every id tried. Any other failure, such as a key that cannot be read,
/// is not about the id and ends the check at once.
///
/// For a verifier who pinned a program of this build (`build` lists them), a refused proof that
/// verifies under the id of another program of this build is reported as that, as the COMPRESS
/// path reports a bundle that names another program. This only names the reason for a refusal:
/// the proof stays refused, and for any other `--vkey` the refusal is what it was.
fn under_one_id(
    accepted: &[String],
    build: impl FnOnce() -> Vec<&'static str>,
    verifies: impl Fn(&str) -> Result<(), Failure>,
) -> Result<String, Failure> {
    let mut ids: Vec<&str> = accepted.iter().map(String::as_str).collect();
    ids.sort_unstable();
    ids.dedup();
    if ids.is_empty() {
        return Err(Failure::Input(anyhow::anyhow!(
            "no program id to check the proof under: pass --vkey"
        )));
    }
    let mut refusals = Vec::with_capacity(ids.len());
    for id in &ids {
        match verifies(id) {
            Ok(()) => return Ok(id.to_string()),
            Err(Failure::ProofRejected(why)) => refusals.push(format!("under {id}: {why}")),
            Err(other) => return Err(other),
        }
    }
    let build = build();
    if ids.iter().any(|id| build.contains(id)) {
        let other = build
            .iter()
            .filter(|id| !ids.contains(id))
            .find(|id| verifies(id).is_ok());
        if let Some(found) = other {
            return Err(Failure::VkeyMismatch {
                expected: ids.join(" or "),
                found: found.to_string(),
                shown_by: IdShownBy::Wrap,
            });
        }
    }
    Err(Failure::ProofRejected(match &refusals[..] {
        [only] => only.clone(),
        all => format!(
            "it verifies under none of the {} program ids given ({})",
            all.len(),
            all.join("; ")
        ),
    }))
}

/// The proof is valid for the program `--vkey` names. If that program committed the checker id
/// of this build's other checker, `--vkey` and `--checker` name different guests: the verifier's
/// two arguments disagree, and the proof is not at fault.
fn refuse_contradictory_arguments(checker: Checker, committed: &[u8]) -> Result<(), Failure> {
    let Ok(found) = PublicStatement::decode(committed) else {
        return Ok(());
    };
    match Checker::of_checker_id(&found.checker_id) {
        Some(other) if other != checker => Err(Failure::Input(anyhow::anyhow!(
            "--vkey and --checker disagree: the proof is valid for the guest that --vkey names, \
             and that guest commits the checker id of `--checker {}`, but --checker is {}",
            other.name(),
            checker.name()
        ))),
        _ => Ok(()),
    }
}

pub fn run(a: VerifyArgs) -> Result<Verified, Failure> {
    let accepted = a
        .vkeys
        .iter()
        .map(|v| normalize_vkey(v))
        .collect::<Result<Vec<String>>>()?;
    let committed = read(&a.public_dir, layout::COMMITTED)?;
    // The target is the verifier's choice, never the prover's.
    let target = a.theorem;
    // Cryptographic proof verification and Challenge export / public-environment loading are
    // independent; run them concurrently and evaluate errors in the original order so exit codes
    // and diagnostics stay unchanged.
    let (proof_res, expectation_res) = std::thread::scope(|scope| {
        let proof_job = scope.spawn(|| {
            if let Some(trust) = &a.wrap {
                verify_wrapped(&a.public_dir, trust, &accepted, &committed)
            } else {
                verify_compress(&a.public_dir, &accepted, &committed)
            }
        });
        let expect_job = scope.spawn(|| {
            public::expectation(
                &a.challenge,
                a.project.as_deref(),
                &target,
                &a.env_args,
                a.checker,
            )
        });
        (proof_job.join().unwrap(), expect_job.join().unwrap())
    });
    // The program the proof is of: the one of the accepted ids that the bundle names, or that
    // the wrapped proof verifies under. From here on the two kinds of proof are under one rule.
    let vkey = proof_res?;
    refuse_contradictory_arguments(a.checker, &committed)?;
    let e = expectation_res?;
    let target_type = crate::pretty::target_type(&e.challenge_export, &target)?;
    // A proof made in several parts commits the single run's statement under the split
    // checker's identity. The program `--vkey` pinned decides what its statement means, and
    // the aggregator commits that identity and the single-run guests never do, so the committed
    // identity says which of the two expectations the pinned program is held to. A verifier
    // can therefore give both ids, and need not know how the proof was made.
    let statement = if commits_split_checker(&committed) {
        if a.checker != Checker::Nanoda {
            return Err(Failure::Input(anyhow::anyhow!(
                "the proof is made in several parts, which only the default checker makes: \
                 leave out --checker {}",
                a.checker.name()
            )));
        }
        e.statement.with_split_checker()
    } else {
        e.statement
    };
    judge(&statement, &committed)?;
    Ok(Verified {
        statement,
        target_type,
        vkey,
    })
}

/// Whether the committed statement carries the split checker's identity, as the aggregator of
/// a proof made in several parts commits it.
fn commits_split_checker(committed: &[u8]) -> bool {
    PublicStatement::decode(committed).is_ok_and(|s| s.checker_id == stmt::checker_id_split())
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

    // A proof that differs from the expected statement in the checker's identity alone is not
    // a proof of another statement, and is not called one: the headline says what differs.
    #[test]
    fn a_proof_checked_by_another_version_is_not_called_another_statement() {
        let other_statement = "REJECTED: the proof is valid but proves a different statement:";
        let said = |mutate: &dyn Fn(&mut PublicStatement)| {
            let mut found = st();
            mutate(&mut found);
            let refused = judge(&st(), &found.encode()).unwrap_err();
            assert_eq!(refused.exit_code(), 5);
            refused.to_string()
        };
        // The id of no checker of this build: another version's.
        let version = said(&|s| s.checker_id = [9; 32]);
        let mut lines = version.lines();
        assert_eq!(
            lines.next().unwrap(),
            "REJECTED: the proof is valid, but it was checked by another version of the checker \
             than this pico-lean's:"
        );
        assert!(lines
            .next()
            .unwrap()
            .starts_with("  checker_id: expected 0x01"));
        let last = lines.next().unwrap();
        assert!(
            last.contains("every other field is the one expected")
                && last.ends_with("with the pico-lean version it was made with"),
            "{version}"
        );
        assert_eq!(lines.next(), None);
        // The id of one of this build's checkers: named, and no other version is spoken of.
        let both = Checker::Both.checker_id();
        let checker = said(&|s| s.checker_id = both);
        assert!(
            checker.starts_with(
                "REJECTED: the proof is valid, but it was checked by another checker than the \
                 one expected:\n  checker_id: "
            ) && checker.ends_with("the proof commits the checker id of `--checker both`")
                && !checker.contains("version"),
            "{checker}"
        );
        // Anything else that differs, with the checker's identity or without it: another
        // statement, as before.
        type Mutation = Box<dyn Fn(&mut PublicStatement)>;
        let others: Vec<Mutation> = vec![
            Box::new(|s| s.statement_digest[0] ^= 1),
            Box::new(|s| {
                s.checker_id = [9; 32];
                s.public_env_root[0] ^= 1
            }),
            Box::new(|s| s.lean_export_format = "3.1.1".into()),
        ];
        for mutate in &others {
            let text = said(mutate.as_ref());
            assert!(text.starts_with(other_statement), "{text}");
            assert!(!text.contains("every other field"), "{text}");
        }
    }

    #[test]
    fn exit_codes_are_distinct() {
        let codes = [
            Failure::Input(anyhow::anyhow!("x")).exit_code(),
            Failure::VkeyMismatch {
                expected: String::new(),
                found: String::new(),
                shown_by: IdShownBy::Bundle,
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

    /// The digest `examples/regen-proofs.sh` records in `examples/proofs.tsv` for the files a
    /// shipped proof was made from: SHA-256 over the `sha256sum` lines, in byte order of the
    /// paths, of `lean-toolchain`, `lakefile.toml`, a `lake-manifest.json` that lists packages,
    /// and every `.lean` file of the example except the proof file.
    fn example_inputs_digest(dir: &Path, proof: &str) -> String {
        use sha2::{Digest, Sha256};
        fn lean_files(dir: &Path, rel: &str, out: &mut Vec<String>) {
            for entry in std::fs::read_dir(dir).unwrap() {
                let entry = entry.unwrap();
                let name = entry.file_name().into_string().unwrap();
                let path = if rel.is_empty() {
                    name.clone()
                } else {
                    format!("{rel}/{name}")
                };
                if entry.file_type().unwrap().is_dir() {
                    if name != ".lake" {
                        lean_files(&entry.path(), &path, out);
                    }
                } else if name.ends_with(".lean") {
                    out.push(path);
                }
            }
        }
        let mut files = vec!["lean-toolchain".to_string()];
        if dir.join("lakefile.toml").is_file() {
            files.push("lakefile.toml".into());
        }
        let manifest = std::fs::read_to_string(dir.join("lake-manifest.json")).unwrap_or_default();
        if manifest.contains("\"url\"") {
            files.push("lake-manifest.json".into());
        }
        lean_files(dir, "", &mut files);
        files.retain(|f| f != proof);
        files.sort();
        files.dedup();
        let mut lines = String::new();
        for f in &files {
            let bytes = std::fs::read(dir.join(f)).unwrap();
            lines += &format!("{}  {f}\n", hex::encode(Sha256::digest(&bytes)));
        }
        hex::encode(Sha256::digest(lines.as_bytes()))
    }

    /// Every proof listed in `examples/proofs.tsv` is current. It passes the proof check under the
    /// program id the README states, commits the listed theorem and this source's checker id,
    /// and was made from the example's files as they are now. The guide has a command for it
    /// that names that theorem. The comparison with the Challenge's statement needs Lean:
    /// `tests/run_matrix.sh`, cases EP.
    #[test]
    fn shipped_example_proofs_verify_under_the_readme_program_id() {
        const REGENERATE: &str = "regenerate the proofs with examples/regen-proofs.sh";
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let readme = std::fs::read_to_string(root.join("README.md")).unwrap();
        let is_id = |l: &&str| l.len() == 66 && normalize_vkey(l).is_ok_and(|id| id == **l);
        let id = readme
            .lines()
            .find(is_id)
            .expect("README.md states the program id on a line of its own");
        let guide = std::fs::read_to_string(root.join("VERIFYING.md")).unwrap();
        // The guide word by word: a command's flag is followed by its value.
        let words: Vec<&str> = guide.split_whitespace().collect();
        let manifest = std::fs::read_to_string(root.join("examples/proofs.tsv")).unwrap();
        let rows = manifest
            .lines()
            .filter(|l| !l.is_empty() && !l.starts_with('#'));
        let mut checked = 0;
        for row in rows {
            let [example, theorem, _challenge, proof, inputs] =
                row.split('\t').collect::<Vec<_>>()[..]
            else {
                panic!("examples/proofs.tsv: expected 5 tab-separated fields in `{row}`")
            };
            let example_dir = root.join("examples").join(example);
            let dir = example_dir.join("proof/public");
            let committed = read(&dir, layout::COMMITTED).unwrap();
            if let Err(e) = verify_compress(&dir, &[id.to_string()], &committed) {
                panic!("{example}: {e}\n{REGENERATE}");
            }
            let committed = PublicStatement::decode(&committed).unwrap();
            assert_eq!(committed.target, theorem, "{example}");
            assert_eq!(
                committed.checker_id,
                stmt::checker_id(),
                "{example}: the proof is from another version of the checker; {REGENERATE}"
            );
            assert_eq!(
                example_inputs_digest(&example_dir, proof),
                inputs,
                "{example}: its Challenge, another .lean file (the proof file excepted), its \
                 lakefile, lean-toolchain or lake-manifest.json changed since the proof was made; \
                 {REGENERATE} {example} (with PL_RECHECK=1 if the statement and the public \
                 environment are unchanged)"
            );
            // The guide has a command for this example: `--theorem <theorem>`.
            assert!(
                words
                    .windows(2)
                    .any(|w| w[0] == "--theorem" && w[1] == theorem),
                "VERIFYING.md has no command with `--theorem {theorem}`"
            );
            checked += 1;
        }
        assert!(checked > 0, "examples/proofs.tsv lists no proof");
    }

    #[test]
    fn missing_public_file_is_input_failure() {
        let d = tempfile::tempdir().unwrap();
        let r = run(VerifyArgs {
            public_dir: d.path().into(),
            challenge: d.path().join("C.lean"),
            project: None,
            vkeys: vec!["00".repeat(32)],
            wrap: None,
            theorem: "Foo.t".into(),
            checker: Default::default(),
            env_args: Default::default(),
        });
        assert!(matches!(r, Err(Failure::Input(_))));
    }

    /// The same statement as each guest commits it differs in the checker id alone, and the
    /// refusal names the checker the proof was made with.
    #[test]
    fn a_statement_of_one_guest_is_refused_as_the_other() {
        for (expected, made_with) in [
            (Checker::Nanoda, Checker::Both),
            (Checker::Both, Checker::Nanoda),
        ] {
            let committed = made_with.stamp(st()).encode();
            judge(&made_with.stamp(st()), &committed).unwrap();
            let f = judge(&expected.stamp(st()), &committed).unwrap_err();
            assert_eq!(f.exit_code(), 5);
            match &f {
                Failure::StatementMismatch(d) => {
                    assert_eq!(d.len(), 1);
                    assert_eq!(d[0].field, "checker_id");
                }
                other => panic!("{other:?}"),
            }
            let message = f.to_string();
            let hint = format!("the checker id of `--checker {}`", made_with.name());
            assert!(message.contains(&hint), "{message}");
        }
    }

    /// A proof valid for the guest `--vkey` names that commits the other checker's id means the
    /// verifier's `--vkey` and `--checker` disagree: an input error, before the Lean side runs.
    #[test]
    fn contradictory_vkey_and_checker_are_an_input_error() {
        for (checker, made_with) in [
            (Checker::Nanoda, Checker::Both),
            (Checker::Both, Checker::Nanoda),
        ] {
            let committed = made_with.stamp(st()).encode();
            refuse_contradictory_arguments(made_with, &committed).unwrap();
            let f = refuse_contradictory_arguments(checker, &committed).unwrap_err();
            assert_eq!(f.exit_code(), 1);
            let message = f.to_string();
            assert!(
                message.contains("--vkey and --checker disagree")
                    && message.contains(&format!("`--checker {}`", made_with.name()))
                    && message.contains(&format!("--checker is {}", checker.name())),
                "{message}"
            );
        }
        // A checker id of no guest of this build, and bytes that are no statement, are left to
        // the comparison with the expected statement.
        refuse_contradictory_arguments(Checker::Nanoda, &st().encode()).unwrap();
        refuse_contradictory_arguments(Checker::Both, b"junk").unwrap();
    }

    /// A proof made in several parts commits the single run's statement under the split
    /// checker's identity: against the single run's expectation it fails on `checker_id`
    /// alone, and the single run's bytes fail against the split expectation the same way.
    #[test]
    fn a_split_statement_and_a_single_runs_differ_in_the_checker_id_alone() {
        let split = st().with_split_checker();
        assert!(commits_split_checker(&split.encode()));
        assert!(!commits_split_checker(&st().encode()));
        judge(&split, &split.encode()).unwrap();
        for (expected, committed) in [(st(), split.encode()), (split.clone(), st().encode())] {
            match judge(&expected, &committed).unwrap_err() {
                Failure::StatementMismatch(d) => {
                    assert_eq!(d.len(), 1);
                    assert_eq!(d[0].field, "checker_id");
                }
                other => panic!("{other:?}"),
            }
        }
        // The split checker's id is no `--checker`'s: left to the comparison.
        refuse_contradictory_arguments(Checker::Nanoda, &split.encode()).unwrap();
        refuse_contradictory_arguments(Checker::Both, &split.encode()).unwrap();
    }

    /// A proof for the other embedded guest is refused with exit 3, and the message says which
    /// guest each id is.
    #[test]
    #[cfg(all(pico_lean_embedded_elf, pico_lean_embedded_elf_both))]
    fn a_proof_for_the_other_guest_names_both_guests() {
        let id = |c: Checker| c.embedded_vkey().unwrap().to_string();
        for (shown_by, how) in [
            (IdShownBy::Bundle, "the bundle names"),
            (IdShownBy::Wrap, "the proof verifies under the id of"),
        ] {
            let f = Failure::VkeyMismatch {
                expected: id(Checker::Nanoda),
                found: id(Checker::Both),
                shown_by,
            };
            assert_eq!(f.exit_code(), 3);
            let message = f.to_string();
            assert!(
                message.contains(&format!("{how} this build's `--checker both` guest"))
                    && message.contains("the expected id is this build's `--checker nanoda` guest"),
                "{message}"
            );
        }
        // An id of no guest of this build is not attributed to one.
        let f = Failure::VkeyMismatch {
            expected: id(Checker::Both),
            found: "0x".to_string() + &"11".repeat(32),
            shown_by: IdShownBy::Bundle,
        };
        let message = f.to_string();
        assert_eq!(message.lines().count(), 2, "{message}");
    }

    /// `verify` checks a proof under the program ids it was given and no other. No proof is
    /// needed: a bundle for a program is made from its ELF, and the id is looked at before the
    /// proof.
    #[test]
    #[cfg(pico_lean_embedded_elf)]
    fn a_proof_is_checked_only_under_an_id_the_verifier_gave() {
        use crate::vkey::{vkey_of_elf, Program};
        use pico_vm::mle::machine::vk_bundle::{encode_vk_bundle_v3, riscv_vm_vk_for_elf};
        let agg = Program::Agg.embedded_elf().unwrap();
        let id = vkey_of_elf(agg).unwrap();
        let bundle = encode_vk_bundle_v3(
            &riscv_vm_vk_for_elf(agg).unwrap(),
            &crate::splitprove::shipped_map().unwrap(),
        )
        .unwrap();
        let d = tempfile::tempdir().unwrap();
        std::fs::write(d.path().join(layout::BUNDLE), &bundle).unwrap();
        std::fs::write(d.path().join(layout::PROOF), b"not a proof").unwrap();
        let other = format!("0x{}", "00".repeat(32));

        // The bundle names the aggregator; the verifier pinned another program: exit 3, and
        // the message names both.
        let e = verify_compress(d.path(), std::slice::from_ref(&other), b"x").unwrap_err();
        assert_eq!(e.exit_code(), 3, "{e}");
        assert!(
            e.to_string().contains(&id) && e.to_string().contains(&other),
            "{e}"
        );
        // Pinned, alone or beside another id: the proof itself is looked at, and refused.
        for accepted in [vec![id.clone()], vec![other.clone(), id.clone()]] {
            let e = verify_compress(d.path(), &accepted, b"x").unwrap_err();
            assert_eq!(e.exit_code(), 4, "{e}");
        }
    }

    /// A wrapped proof is not trusted to name its program, so it is checked under each id
    /// given: the answer is the id it verifies under, whatever the order of the ids and however
    /// often one is given.
    #[test]
    fn a_wrapped_proof_is_checked_under_each_id_given() {
        use std::cell::RefCell;
        let ids = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let nothing_of_this_build = Vec::new;
        // A proof of program "b": the check says so for any other id.
        let tried = RefCell::new(Vec::new());
        let of_b = |id: &str| {
            tried.borrow_mut().push(id.to_string());
            match id {
                "b" => Ok(()),
                other => Err(Failure::ProofRejected(format!("not for {other}"))),
            }
        };
        for accepted in [
            ids(&["a", "b"]),
            ids(&["b", "a"]),
            ids(&["b", "a", "b", "a"]),
            ids(&["b"]),
        ] {
            tried.borrow_mut().clear();
            let found = under_one_id(&accepted, nothing_of_this_build, of_b).unwrap();
            assert_eq!(found, "b", "{accepted:?}");
            // Each id once, in the same order whatever the order they were given in.
            let expected = if accepted.len() == 1 {
                ids(&["b"])
            } else {
                ids(&["a", "b"])
            };
            assert_eq!(*tried.borrow(), expected, "{accepted:?}");
        }
        // Under none: refused as an invalid proof, and every id tried is named, in one order.
        let messages: Vec<String> = [ids(&["a", "c"]), ids(&["c", "a", "c"])]
            .iter()
            .map(|accepted| {
                let e = under_one_id(accepted, nothing_of_this_build, of_b).unwrap_err();
                assert_eq!(e.exit_code(), 4, "{e}");
                e.to_string()
            })
            .collect();
        assert_eq!(messages[0], messages[1]);
        assert!(
            messages[0].contains(
                "it verifies under none of the 2 program ids given (under a: not for a; under \
                 c: not for c)"
            ),
            "{}",
            messages[0]
        );
        let e = under_one_id(&ids(&["a"]), nothing_of_this_build, of_b).unwrap_err();
        assert_eq!(
            e.to_string(),
            "REJECTED: the proof is invalid: under a: not for a"
        );
        // A failure that is not about the id ends the check: no other id is tried.
        tried.borrow_mut().clear();
        let unreadable = |id: &str| {
            tried.borrow_mut().push(id.to_string());
            Err(Failure::Input(anyhow::anyhow!("the key cannot be read")))
        };
        let e = under_one_id(&ids(&["b", "a"]), nothing_of_this_build, unreadable).unwrap_err();
        assert_eq!(e.exit_code(), 1, "{e}");
        assert_eq!(*tried.borrow(), ids(&["a"]));
        // No id at all is the verifier's mistake, not the proof's.
        let e = under_one_id(&[], nothing_of_this_build, of_b).unwrap_err();
        assert_eq!(e.exit_code(), 1, "{e}");
    }

    /// A verifier who pinned a program of this build is told when the refused proof is of
    /// another program of this build; with ids of no program of this build nothing more is
    /// tried, and the refusal is what it was.
    #[test]
    fn a_wrapped_proof_of_another_program_of_this_build_is_named() {
        let ids = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let build = || vec!["single", "both", "agg"];
        let of_agg = |id: &str| match id {
            "agg" => Ok(()),
            other => Err(Failure::ProofRejected(format!("not for {other}"))),
        };
        match under_one_id(&ids(&["single", "both"]), build, of_agg).unwrap_err() {
            Failure::VkeyMismatch {
                expected,
                found,
                shown_by,
            } => {
                assert_eq!(expected, "both or single");
                assert_eq!(found, "agg");
                assert_eq!(shown_by, IdShownBy::Wrap);
            }
            other => panic!("{other}"),
        }
        // With the aggregator's id among those given, the proof is accepted under it.
        let found = under_one_id(&ids(&["single", "agg"]), build, of_agg).unwrap();
        assert_eq!(found, "agg");
        // Ids of no program of this build: the proof is not tried under this build's.
        let e = under_one_id(&ids(&["elsewhere"]), build, of_agg).unwrap_err();
        assert_eq!(e.exit_code(), 4, "{e}");
    }
}
