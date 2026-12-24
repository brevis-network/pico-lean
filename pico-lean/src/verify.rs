//! `pico-lean verify` uses the verifier's own Challenge project and guest id, plus a trusted
//! verifying key for Groth16. Recompute the expected bytes locally from the Challenge export
//! and public environment, then compare them byte for byte with the authenticated output.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

use crate::{
    checker::Checker,
    groth16, layout, public,
    stmt::{self, PublicStatement, SegmentStatement, EMPTY_PRIV_ROOT},
    vkey::{normalize_vkey, vkey_of_bundle},
};

/// Upper bound on segment count in a chained proof directory.
pub const MAX_SEGMENTS: usize = 4096;

pub struct VerifyArgs {
    pub public_dir: PathBuf,
    pub challenge: PathBuf,
    pub project: Option<PathBuf>,
    pub vkey: String,
    pub groth16_vk: Option<PathBuf>,
    pub theorem: String,
    /// The checker this verifier expects the guest to have run.
    pub checker: Checker,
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
    /// The proof is for another guest program: the COMPRESS bundle names it, or the Groth16
    /// proof verifies under the id of this build's other guest. Exit 3.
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
    /// The Groth16 proof verifies with that id as its public input.
    Groth16,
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
                        IdShownBy::Groth16 => "the proof verifies under the id of",
                    };
                    write!(f, "\n  {how} this build's `--checker {}` guest", c.name())?;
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
                    if d.field == "checker_id" {
                        if let Some(c) = Checker::ALL
                            .into_iter()
                            .find(|c| stmt::hex32(&c.checker_id()) == d.found)
                        {
                            write!(
                                f,
                                "\n  the proof commits the checker id of `--checker {}`",
                                c.name()
                            )?;
                        }
                    }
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

/// Verify that a non-empty ordered list of authenticated `SegmentStatement` byte slices forms a
/// valid private-environment chain `(EMPTY_PRIV_ROOT -> ... -> priv_root_K)` under one shared
/// `chain_commitment` and proves `expected` at the final segment.
pub fn judge_segment_chain(
    expected: &PublicStatement,
    seg_committeds: &[Vec<u8>],
) -> Result<(), Failure> {
    if seg_committeds.is_empty() {
        return Err(Failure::StatementMismatch(vec![FieldDiff {
            field: "segments",
            expected: "at least 1 segment".into(),
            found: "0 segments".into(),
        }]));
    }
    let mut segs = Vec::with_capacity(seg_committeds.len());
    for (idx, raw) in seg_committeds.iter().enumerate() {
        match SegmentStatement::decode(raw) {
            Ok(s) => {
                if s.encode() != *raw {
                    return Err(Failure::StatementMismatch(vec![FieldDiff {
                        field: "encoding",
                        expected: format!("segment {idx:04} canonical"),
                        found: "non-canonical".into(),
                    }]));
                }
                segs.push(s);
            }
            Err(e) => {
                return Err(Failure::StatementMismatch(vec![FieldDiff {
                    field: "committed bytes",
                    expected: format!("segment {idx:04} SegmentStatement"),
                    found: format!("undecodable ({e})"),
                }]));
            }
        }
    }

    let mut diffs = Vec::new();
    let expected_chain = segs[0].chain_commitment;
    if segs[0].priv_root_in != EMPTY_PRIV_ROOT {
        diffs.push(FieldDiff {
            field: "priv_root_in",
            expected: stmt::hex32(&EMPTY_PRIV_ROOT),
            found: stmt::hex32(&segs[0].priv_root_in),
        });
    }

    let last_idx = segs.len() - 1;
    for (i, s) in segs.iter().enumerate() {
        let mut cmp = |field, e: String, f: String| {
            if e != f {
                diffs.push(FieldDiff {
                    field,
                    expected: e,
                    found: f,
                });
            }
        };
        cmp(
            "checker_id",
            stmt::hex32(&expected.checker_id),
            stmt::hex32(&s.checker_id),
        );
        cmp(
            "lean_export_format",
            expected.lean_export_format.clone(),
            s.lean_export_format.clone(),
        );
        cmp(
            "public_env_root",
            stmt::hex32(&expected.public_env_root),
            stmt::hex32(&s.public_env_root),
        );
        cmp(
            "axiom_whitelist_digest",
            stmt::hex32(&expected.axiom_whitelist_digest),
            stmt::hex32(&s.axiom_whitelist_digest),
        );
        cmp(
            "verifier_challenge",
            stmt::hex32(&expected.verifier_challenge),
            stmt::hex32(&s.verifier_challenge),
        );
        cmp(
            "chain_commitment",
            stmt::hex32(&expected_chain),
            stmt::hex32(&s.chain_commitment),
        );
        if i < last_idx {
            if s.is_final {
                cmp(
                    "is_final",
                    "false (intermediate segment)".into(),
                    "true".into(),
                );
            }
            if s.priv_root_out != segs[i + 1].priv_root_in {
                cmp(
                    "priv_root_chain",
                    stmt::hex32(&s.priv_root_out),
                    stmt::hex32(&segs[i + 1].priv_root_in),
                );
            }
        } else {
            if !s.is_final {
                cmp("is_final", "true (final segment)".into(), "false".into());
            }
            cmp("target", expected.target.clone(), s.target.clone());
            cmp(
                "statement_digest",
                stmt::hex32(&expected.statement_digest),
                stmt::hex32(&s.statement_digest),
            );
        }
    }

    if diffs.is_empty() {
        Ok(())
    } else {
        Err(Failure::StatementMismatch(diffs))
    }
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
            shown_by: IdShownBy::Bundle,
        });
    }
    pico_verifier::verify_compress(&bundle, &envelope, committed)
        .map_err(|e| Failure::ProofRejected(e.to_string()))
}

/// The program id is a public input of a Groth16 proof, so a proof for another guest fails the
/// check like any invalid proof. For a verifier who pinned one guest of this build, a rejected
/// proof that verifies under the id of the other guest is reported as that, as the COMPRESS path
/// does. This only names the reason for a refusal: the proof stays refused, and for any other
/// `--vkey` the refusal is what it was.
fn verify_groth16(
    dir: &Path,
    vk: &Path,
    expected_vkey: &str,
    committed: &[u8],
) -> Result<(), Failure> {
    let proof = read(dir, layout::GROTH16_PROOF)?;
    let refused = match groth16::verify(dir, vk, &proof, expected_vkey, committed) {
        Err(Failure::ProofRejected(e)) => e,
        other => return other,
    };
    let other_guest = Checker::of_vkey(expected_vkey).and_then(|pinned| {
        Checker::ALL
            .into_iter()
            .filter(|c| *c != pinned)
            .filter_map(Checker::embedded_vkey)
            .find(|id| groth16::verify(dir, vk, &proof, id, committed).is_ok())
    });
    Err(match other_guest {
        Some(found) => Failure::VkeyMismatch {
            expected: expected_vkey.to_string(),
            found: found.to_string(),
            shown_by: IdShownBy::Groth16,
        },
        None => Failure::ProofRejected(refused),
    })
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

/// The segment directories, which must be `0000`, `0001`, … without a gap. The prover chose the
/// names: they are escaped wherever they are printed.
fn segment_names(segments_dir: &Path) -> Result<Vec<String>, Failure> {
    let mut names = Vec::new();
    for entry in std::fs::read_dir(segments_dir)
        .with_context(|| format!("cannot read `{}`", segments_dir.display()))?
    {
        let entry = entry.with_context(|| format!("reading `{}`", segments_dir.display()))?;
        let name = entry
            .file_name()
            .into_string()
            .map_err(|_| anyhow::anyhow!("non-UTF-8 entry in `{}`", segments_dir.display()))?;
        let ft = entry
            .file_type()
            .with_context(|| format!("`{}` in `{}`", printable(&name), segments_dir.display()))?;
        if !ft.is_dir() {
            // What a Mac leaves behind (`.DS_Store`, `._0000`); nothing reads it.
            if name.starts_with('.') {
                continue;
            }
            return Err(Failure::Input(anyhow::anyhow!(
                "unexpected non-directory `{}` inside `{}`",
                printable(&name),
                segments_dir.display()
            )));
        }
        names.push(name);
    }
    names.sort();
    if names.is_empty() || names.len() > MAX_SEGMENTS {
        return Err(Failure::Input(anyhow::anyhow!(
            "`{}` holds {} segment(s); expected 1..={MAX_SEGMENTS}",
            segments_dir.display(),
            names.len()
        )));
    }
    for (idx, name) in names.iter().enumerate() {
        let want = format!("{idx:04}");
        if name != &want {
            return Err(Failure::Input(anyhow::anyhow!(
                "expected segment directory `{want}` in `{}`, found `{}`",
                segments_dir.display(),
                printable(name)
            )));
        }
    }
    Ok(names)
}

fn read_and_verify_segments(
    public_dir: &Path,
    segments_dir: &Path,
    expected_vkey: String,
) -> Result<Vec<Vec<u8>>, Failure> {
    let meta = std::fs::symlink_metadata(segments_dir)
        .with_context(|| format!("cannot read `{}`", segments_dir.display()))?;
    if !meta.is_dir() {
        return Err(Failure::Input(anyhow::anyhow!(
            "`{}` is not a directory",
            segments_dir.display()
        )));
    }
    let bundle = read(public_dir, layout::BUNDLE)?;
    let found_vkey = vkey_of_bundle(&bundle).map_err(|e| Failure::ProofRejected(e.to_string()))?;
    if found_vkey != expected_vkey {
        return Err(Failure::VkeyMismatch {
            expected: expected_vkey,
            found: found_vkey,
            shown_by: IdShownBy::Bundle,
        });
    }

    let names = segment_names(segments_dir)?;
    let mut committeds = Vec::with_capacity(names.len());
    for name in &names {
        let seg_dir = segments_dir.join(name);
        let proof = read(&seg_dir, layout::PROOF)?;
        let committed = read(&seg_dir, layout::COMMITTED)?;
        pico_verifier::verify_compress(&bundle, &proof, &committed)
            .map_err(|e| Failure::ProofRejected(format!("segment {name}: {e}")))?;
        committeds.push(committed);
    }
    Ok(committeds)
}

pub fn run(a: VerifyArgs) -> Result<Verified, Failure> {
    let expected_vkey = normalize_vkey(&a.vkey)?;
    let segments_dir = a.public_dir.join(layout::SEGMENTS_DIR);
    let has_segments = std::fs::symlink_metadata(&segments_dir).is_ok();
    let has_single = [layout::COMMITTED, layout::PROOF, layout::GROTH16_PROOF]
        .iter()
        .any(|f| std::fs::symlink_metadata(a.public_dir.join(f)).is_ok());
    if has_segments && has_single {
        return Err(Failure::Input(anyhow::anyhow!(
            "ambiguous proof directory `{}`: contains both single-proof files and `segments/`",
            a.public_dir.display()
        )));
    }

    enum VerifiedBytes {
        Single(Vec<u8>),
        Segmented(Vec<Vec<u8>>),
    }

    let verified_bytes = if has_segments {
        if a.groth16_vk.is_some() {
            return Err(Failure::Input(anyhow::anyhow!(
                "--groth16 cannot verify a multi-segment COMPRESS proof directory"
            )));
        }
        if a.checker != Checker::Nanoda {
            return Err(Failure::Input(anyhow::anyhow!(
                "segmented proofs require `--checker nanoda`"
            )));
        }
        VerifiedBytes::Segmented(read_and_verify_segments(
            &a.public_dir,
            &segments_dir,
            expected_vkey,
        )?)
    } else {
        let committed = read(&a.public_dir, layout::COMMITTED)?;
        if let Some(vk) = &a.groth16_vk {
            verify_groth16(&a.public_dir, vk, &expected_vkey, &committed)?;
        } else {
            verify_compress(&a.public_dir, expected_vkey, &committed)?;
        }
        refuse_contradictory_arguments(a.checker, &committed)?;
        VerifiedBytes::Single(committed)
    };

    // The target is the verifier's choice, never the prover's.
    let target = a.theorem;
    let e = public::expectation(
        &a.challenge,
        a.project.as_deref(),
        &target,
        &a.env_args,
        a.verifier_challenge.unwrap_or_default(),
        a.checker,
    )?;
    let target_type = crate::pretty::target_type(&e.challenge_export, &target)?;
    let expected = Verified {
        statement: e.statement,
        target_type,
    };
    match &verified_bytes {
        VerifiedBytes::Single(committed) => judge(&expected.statement, committed)?,
        VerifiedBytes::Segmented(segs) => judge_segment_chain(&expected.statement, segs)?,
    }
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

    #[test]
    fn segment_names_cannot_write_to_the_terminal() {
        let d = tempfile::tempdir().unwrap();
        let forged = "x\r\u{1b}[2KVERIFIED: `Foo.t` has a proof\n";
        let refused = |make: &dyn Fn(&Path)| {
            let dir = tempfile::tempdir_in(d.path()).unwrap();
            std::fs::create_dir(dir.path().join("0000")).unwrap();
            make(dir.path());
            let e = segment_names(dir.path()).unwrap_err();
            assert_eq!(e.exit_code(), 1);
            let shown = e.to_string();
            assert!(!shown.contains(char::is_control), "{shown:?}");
            shown
        };
        let shown = refused(&|dir| std::fs::write(dir.join(forged), b"").unwrap());
        assert!(shown.contains(r"unexpected non-directory `x\r\u{1b}[2KVERIFIED"));
        let shown = refused(&|dir| std::fs::create_dir(dir.join(forged)).unwrap());
        assert!(shown.contains(r"found `x\r\u{1b}[2KVERIFIED"));
        refused(&|dir| std::fs::create_dir(dir.join("0002")).unwrap());
    }

    #[test]
    fn files_a_mac_leaves_among_the_segments_are_ignored() {
        let d = tempfile::tempdir().unwrap();
        for name in ["0001", "0000"] {
            std::fs::create_dir(d.path().join(name)).unwrap();
        }
        std::fs::write(d.path().join(".DS_Store"), b"").unwrap();
        std::fs::write(d.path().join("._0000"), b"").unwrap();
        assert_eq!(segment_names(d.path()).unwrap(), ["0000", "0001"]);
        std::fs::write(d.path().join("note.txt"), b"").unwrap();
        assert!(segment_names(d.path()).is_err());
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
    /// program id the README states, commits the listed theorem and verifier challenge and this
    /// source's checker id, and was made from the example's files as they are now. The guide's
    /// command for it names that theorem and passes that challenge value. The comparison with
    /// the Challenge's statement needs Lean: `tests/run_matrix.sh`, cases EP.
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
        let mut listed = Vec::new();
        let manifest = std::fs::read_to_string(root.join("examples/proofs.tsv")).unwrap();
        let rows = manifest
            .lines()
            .filter(|l| !l.is_empty() && !l.starts_with('#'));
        let mut checked = 0;
        for row in rows {
            let [example, theorem, _challenge, proof, vc, inputs] =
                row.split('\t').collect::<Vec<_>>()[..]
            else {
                panic!("examples/proofs.tsv: expected 6 tab-separated fields in `{row}`")
            };
            let example_dir = root.join("examples").join(example);
            let dir = example_dir.join("proof/public");
            let committed = read(&dir, layout::COMMITTED).unwrap();
            if let Err(e) = verify_compress(&dir, id.to_string(), &committed) {
                panic!("{example}: {e}\n{REGENERATE}");
            }
            let committed = PublicStatement::decode(&committed).unwrap();
            assert_eq!(committed.target, theorem, "{example}");
            assert_eq!(
                committed.verifier_challenge,
                public::decode32(vc).unwrap(),
                "{example}"
            );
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
            // The guide's command for this example: `--theorem <theorem>`, then, within the same
            // command, `--verifier-challenge <the listed value>`.
            let command = words
                .windows(2)
                .position(|w| w[0] == "--theorem" && w[1] == theorem)
                .unwrap_or_else(|| {
                    panic!("VERIFYING.md has no command with `--theorem {theorem}`")
                });
            let passed = words[command..]
                .windows(2)
                .take(8)
                .find(|w| w[0] == "--verifier-challenge")
                .map(|w| w[1]);
            assert_eq!(
                passed,
                Some(vc),
                "VERIFYING.md: the command for `{theorem}` passes another verifier challenge \
                 than examples/proofs.tsv lists"
            );
            listed.push(vc);
            checked += 1;
        }
        assert!(checked > 0, "examples/proofs.tsv lists no proof");
        // No command of the guide passes a 32-byte challenge value that the list does not have.
        for w in words.windows(2) {
            if w[0] == "--verifier-challenge" && w[1].len() == 66 && public::decode32(w[1]).is_ok()
            {
                assert!(
                    listed.contains(&w[1]),
                    "VERIFYING.md passes the verifier challenge {}, which examples/proofs.tsv \
                     does not list",
                    w[1]
                );
            }
        }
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
            checker: Default::default(),
            env_args: Default::default(),
            verifier_challenge: None,
        });
        assert!(matches!(r, Err(Failure::Input(_))));
    }

    fn valid_two_seg_chain() -> (PublicStatement, Vec<SegmentStatement>) {
        let exp = st();
        let s0 = SegmentStatement {
            format_version: stmt::SEGMENT_FORMAT_VERSION,
            checker_id: exp.checker_id,
            lean_export_format: exp.lean_export_format.clone(),
            is_final: false,
            target: String::new(),
            statement_digest: [0; 32],
            public_env_root: exp.public_env_root,
            axiom_whitelist_digest: exp.axiom_whitelist_digest,
            verifier_challenge: exp.verifier_challenge,
            chain_commitment: [9; 32],
            priv_root_in: EMPTY_PRIV_ROOT,
            priv_root_out: [7; 32],
        };
        let s1 = SegmentStatement {
            format_version: stmt::SEGMENT_FORMAT_VERSION,
            checker_id: exp.checker_id,
            lean_export_format: exp.lean_export_format.clone(),
            is_final: true,
            target: exp.target.clone(),
            statement_digest: exp.statement_digest,
            public_env_root: exp.public_env_root,
            axiom_whitelist_digest: exp.axiom_whitelist_digest,
            verifier_challenge: exp.verifier_challenge,
            chain_commitment: [9; 32],
            priv_root_in: [7; 32],
            priv_root_out: [8; 32],
        };
        (exp, vec![s0, s1])
    }

    #[test]
    fn segment_chain_enforces_every_link_and_binding() {
        let (exp, chain) = valid_two_seg_chain();
        let enc = |v: &[SegmentStatement]| v.iter().map(|s| s.encode()).collect::<Vec<_>>();
        judge_segment_chain(&exp, &enc(&chain)).unwrap();

        let mut bad = chain.clone();
        bad[0].priv_root_in = [1; 32];
        assert!(matches!(
            judge_segment_chain(&exp, &enc(&bad)),
            Err(Failure::StatementMismatch(d)) if d[0].field == "priv_root_in"
        ));

        let mut bad = chain.clone();
        bad[1].priv_root_in = [6; 32];
        assert!(matches!(
            judge_segment_chain(&exp, &enc(&bad)),
            Err(Failure::StatementMismatch(d)) if d[0].field == "priv_root_chain"
        ));

        let mut bad = chain.clone();
        bad[1].chain_commitment = [10; 32];
        assert!(matches!(
            judge_segment_chain(&exp, &enc(&bad)),
            Err(Failure::StatementMismatch(d)) if d[0].field == "chain_commitment"
        ));

        let mut bad = chain.clone();
        bad[0].is_final = true;
        assert!(matches!(
            judge_segment_chain(&exp, &enc(&bad)),
            Err(Failure::StatementMismatch(d)) if d[0].field == "is_final"
        ));
        let mut bad = chain.clone();
        bad[1].is_final = false;
        bad[1].target.clear();
        bad[1].statement_digest = [0; 32];
        assert!(matches!(
            judge_segment_chain(&exp, &enc(&bad)),
            Err(Failure::StatementMismatch(d)) if d[0].field == "is_final"
        ));

        let mut bad = chain.clone();
        bad[1].statement_digest[0] ^= 1;
        assert!(matches!(
            judge_segment_chain(&exp, &enc(&bad)),
            Err(Failure::StatementMismatch(d)) if d[0].field == "statement_digest"
        ));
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

    /// A proof for the other embedded guest is refused with exit 3, and the message says which
    /// guest each id is.
    #[test]
    #[cfg(all(pico_lean_embedded_elf, pico_lean_embedded_elf_both))]
    fn a_proof_for_the_other_guest_names_both_guests() {
        let id = |c: Checker| c.embedded_vkey().unwrap().to_string();
        for (shown_by, how) in [
            (IdShownBy::Bundle, "the bundle names"),
            (IdShownBy::Groth16, "the proof verifies under the id of"),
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
}
