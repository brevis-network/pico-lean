//! `prove --execute-only` on a development that has to be cut into segments, up to the guest's run
//! of each. No Lean: small scripts stand in for `elan`, `lake` and `leanexport`, and hand out the
//! exports in `fixtures/segments`.

use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::Path,
    process::{Command, Output},
};

const ENV: &str = include_str!("fixtures/segments/env.ndjson");
/// What the private export has after `ENV`. Its private units:
///
/// ```lean
/// inductive Seg.W : Prop | mk : 0 = 0 → Seg.W           -- unit 0
/// theorem Seg.w : Seg.W := .mk rfl                      -- unit 1
/// theorem Seg.pad1 : 1 = 1 := rfl                       -- and so on, up to unit 41
/// theorem Seg.w_value : (Seg.w.rec fun _ => 0) = 0 := rfl   -- unit 42
/// theorem Seg.pad41 : 41 = 41 := rfl                    -- and so on, up to unit 82
/// theorem Seg.target : 0 = 0
/// ```
///
/// `Seg.w_value` holds by `rfl` only once the proof of `Seg.w` is unfolded, so no segment may start
/// between the two.
const PROOF: &str = include_str!("fixtures/segments/proof.ndjson");

fn script(path: &Path, body: String) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, format!("#!/bin/sh\n{body}\n")).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

/// A lake project in `dir`, and the toolchain that serves it.
fn project(dir: &Path) {
    for (name, text) in [
        ("project/lean-toolchain", "leanprover/lean4:v4.36.0\n"),
        ("project/lakefile.toml", "name = \"x\"\n"),
        ("project/Challenge.lean", "-- served by leanexport\n"),
        ("project/MyProof.lean", "-- served by leanexport\n"),
        ("tc/lib/lean/Init.olean", ""),
        ("env.ndjson", ENV),
    ] {
        let path = dir.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    fs::write(dir.join("all.ndjson"), format!("{ENV}{PROOF}")).unwrap();
    let at = dir.display();
    script(&dir.join("bin/elan"), format!("echo '{at}/tc/bin/lean'"));
    script(
        &dir.join("tc/bin/lean"),
        format!(
            "case $1 in --version) echo 'Lean (version 4.36.0)';; \
             *) echo '{at}/tc/lib/lean/Init.olean';; esac"
        ),
    );
    script(&dir.join("tc/bin/lake"), "exit 0".into());
    script(
        &dir.join("tc/bin/leanexport"),
        format!(
            "case $1 in MyProof|Challenge) cat '{at}/all.ndjson';; *) cat '{at}/env.ndjson';; esac"
        ),
    );
}

fn pico_lean(dir: &Path, args: &[&str]) -> Output {
    let path = std::env::var("PATH").unwrap();
    Command::new(env!("CARGO_BIN_EXE_pico-lean"))
        .args(args)
        .current_dir(dir.join("project"))
        .env("PATH", format!("{}:{path}", dir.join("bin").display()))
        .env("PICO_LEAN_CACHE", dir.join("cache"))
        .output()
        .unwrap()
}

#[test]
fn a_development_is_cut_only_where_its_segments_still_pass() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    project(dir);
    let out = pico_lean(
        dir,
        &[
            "prove",
            "MyProof.lean",
            "--theorem",
            "Seg.target",
            "--challenge",
            "Challenge.lean",
            "--no-verifier-challenge",
            "--out",
            "out",
            "--execute-only",
            "--segment-chunks",
            "2",
            "--chunk-size-log2",
            "22",
        ],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("matches the challenge's: true"), "{stdout}");

    let out = dir.join("project/out");
    let plan = fs::read_to_string(out.join("private/segments-dry-run/plan.log")).unwrap();
    assert!(
        plan.contains("`Seg.w_value` (unit 42) unfolds the proof of `Seg.w` (unit 1)"),
        "the first cut was meant to separate the two: {plan}"
    );
    // Private names stay in the private log.
    assert!(!stderr.contains("Seg.w"), "{stderr}");
    let segments = fs::read_dir(out.join("public/segments")).unwrap().count();
    assert!(segments >= 2, "{segments}");
    for i in 0..segments {
        let name = format!("{i:04}");
        assert!(out
            .join("public/segments")
            .join(&name)
            .join("committed.bin")
            .is_file());
        let inputs = out.join("private/segments-dry-run").join(&name);
        assert!(inputs.join("guest-export.bin").is_file());
    }

    // The uncut proof under a limit for each declaration: a small one stops the check, though the
    // parsed export alone takes more than the larger one.
    let private = out.join("private");
    let input = ["guest-export.bin", "request.bin", "witness.bin"].map(|f| private.join(f));
    let input = input.each_ref().map(|p| p.to_str().unwrap());
    for (limit, code) in [("1024", 75), ("65536", 0)] {
        let mut args = vec!["__precheck"];
        args.extend(input);
        args.extend(["0", "nanoda", "--declaration-heap", limit]);
        let out = pico_lean(dir, &args);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(code), "{limit}: {stderr}");
    }
}
