//! The native `pico-gnark` used when neither PICO_GNARK_BIN nor PICO_GNARK_IMAGE is set: one on
//! PATH, else one built once from the Pico source this binary links, cached per source hash.

use std::{
    ffi::OsStr,
    fs,
    io::Write,
    os::unix::{
        fs::{DirBuilderExt, PermissionsExt},
        io::AsRawFd,
    },
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use anyhow::{bail, ensure, Context, Result};
use sha2::{Digest, Sha256};

pub const BIN: &str = "pico-gnark";
/// Bumped whenever the build recipe below changes what it produces.
const RECIPE: &str = "pico-gnark build v1";
const MANUAL: &str = "or set PICO_GNARK_BIN to a built pico-gnark or PICO_GNARK_IMAGE to a \
                      trusted image (see the README's Groth16 section)";

/// The Pico checkout `pico-prover` was built from, recorded by build.rs.
pub fn pico_source() -> Option<&'static Path> {
    option_env!("PICO_LEAN_PICO_SRC").map(Path::new)
}

pub fn is_executable(path: &Path) -> bool {
    path.metadata()
        .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
}

/// The first executable `pico-gnark` on `path` (a PATH value). Empty entries (the current
/// directory) are skipped.
pub fn on_path(path: Option<&OsStr>) -> Option<PathBuf> {
    std::env::split_paths(path?)
        .filter(|dir| dir.is_absolute())
        .map(|dir| dir.join(BIN))
        .find(|bin| is_executable(bin))
}

/// Where the build for `key` lives under the pico-lean cache dir.
pub fn cached(cache: &Path, key: &str) -> PathBuf {
    cache.join("gnark").join(key).join(BIN)
}

/// Hash of everything the build reads from `root`: the workspace manifest, lock and toolchain
/// file, and gnark/ (Go sources and field-ffi) without build outputs or hidden entries.
pub fn source_key(root: &Path) -> Result<String> {
    let mut files = Vec::new();
    for name in [
        "Cargo.toml",
        "Cargo.lock",
        "rust-toolchain",
        "rust-toolchain.toml",
    ] {
        if root.join(name).is_file() {
            files.push(PathBuf::from(name));
        }
    }
    let gnark = root.join("gnark");
    ensure!(gnark.is_dir(), "no gnark/ in {}", root.display());
    collect(root, &gnark, &mut files)?;
    files.sort();
    let mut h = Sha256::new();
    h.update(RECIPE);
    for file in files {
        let name = file.to_string_lossy();
        let data = fs::read(root.join(&file))?;
        h.update((name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        h.update((data.len() as u64).to_le_bytes());
        h.update(&data);
    }
    Ok(hex::encode(&h.finalize()[..16]))
}

fn collect(root: &Path, dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    for entry in fs::read_dir(dir).with_context(|| format!("reading {}", dir.display()))? {
        let entry = entry?;
        let name = entry.file_name();
        if name.to_string_lossy().starts_with('.') || name == "target" {
            continue;
        }
        let kind = entry.file_type()?;
        if kind.is_dir() {
            collect(root, &entry.path(), out)?;
        } else if kind.is_file() {
            out.push(entry.path().strip_prefix(root)?.to_path_buf());
        }
    }
    Ok(())
}

/// The cached `pico-gnark` for `root`, building it first if needed. Concurrent runs serialize on
/// a lock file, and a build appears in the cache only by renaming a complete directory.
pub fn find_or_build(root: &Path, cache: &Path) -> Result<PathBuf> {
    let key = source_key(root)?;
    let bin = cached(cache, &key);
    if is_executable(&bin) {
        return Ok(bin);
    }
    // Building runs the source's build scripts, and the result runs with the witness.
    for d in [root.to_path_buf(), root.join("gnark")] {
        crate::safety::check_trusted_dir(&d).context(
            "not building pico-gnark from this source; set PICO_GNARK_BIN or PICO_GNARK_IMAGE",
        )?;
    }
    check_tools(root)?;
    let dir = cache.join("gnark");
    // Private: what lands here runs with the witness.
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&dir)
        .with_context(|| format!("cannot create `{}`", dir.display()))?;
    crate::safety::check_trusted_dir(&dir)?;
    let lock = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(dir.join(format!("{key}.lock")))?;
    // SAFETY: flock on an open file descriptor; released when `lock` is closed.
    ensure!(
        unsafe { libc::flock(lock.as_raw_fd(), libc::LOCK_EX) } == 0,
        "cannot lock the pico-gnark cache: {}",
        std::io::Error::last_os_error()
    );
    if is_executable(&bin) {
        return Ok(bin);
    }
    // Leftovers of builds of this key that died; only lock holders create them.
    let stale = format!("{key}.tmp-");
    for entry in fs::read_dir(&dir)? {
        let entry = entry?;
        if entry.file_name().to_string_lossy().starts_with(&stale) {
            fs::remove_dir_all(entry.path())?;
        }
    }
    let log = dir.join(format!("{key}.log"));
    eprintln!(
        "building pico-gnark from {} (first --groth16 or --plonk run, about a minute); log in {}",
        root.display(),
        log.display()
    );
    let tmp = tempfile::Builder::new()
        .prefix(&format!("{key}.tmp-"))
        .tempdir_in(&dir)?;
    build(root, tmp.path(), &log).with_context(|| {
        format!(
            "building pico-gnark failed, see {}; fix it, {MANUAL}",
            log.display()
        )
    })?;
    let dest = bin.parent().unwrap();
    if dest.exists() {
        // Left by a build without its binary (removed by hand); we hold the lock.
        fs::remove_dir_all(dest)?;
    }
    fs::rename(tmp.keep(), dest)?;
    Ok(bin)
}

/// The native recipe of docs/wraps.md: field-ffi in a copy of the workspace cut down to it (as in
/// gnark/Dockerfile, so neither the source nor its lock is written), then `go build`.
fn build(root: &Path, out: &Path, log_path: &Path) -> Result<()> {
    let mut log = fs::File::create(log_path)?;
    let ws = out.join("ws");
    let ffi = Path::new("gnark/field-ffi");
    copy_dir(&root.join(ffi), &ws.join(ffi))?;
    if root.join("Cargo.lock").is_file() {
        fs::copy(root.join("Cargo.lock"), ws.join("Cargo.lock"))?;
    }
    fs::write(
        ws.join("Cargo.toml"),
        cut_workspace(&fs::read_to_string(root.join("Cargo.toml"))?)?,
    )?;
    let mut cargo = cargo(root);
    cargo
        .args(["build", "--release", "--package", "field-ffi"])
        .current_dir(&ws)
        .env("CARGO_TARGET_DIR", ws.join("target"));
    run(&mut cargo, &mut log)?;
    let lib = built_lib(&ws.join("target")).context("cargo did not produce libfield_ffi")?;
    fs::copy(&lib, out.join(lib.file_name().unwrap()))?;
    fs::remove_dir_all(&ws)?;
    let mut go = Command::new("go");
    go.args([
        "build",
        "-trimpath",
        "-buildvcs=false",
        "-mod=readonly",
        "-o",
    ])
    .arg(out.join(BIN))
    .arg("./sdk/main")
    .current_dir(root.join("gnark"))
    // A host binary from this module alone, with the `go` checked above (no toolchain download).
    .env_remove("GOFLAGS")
    .env_remove("GOOS")
    .env_remove("GOARCH")
    .env("GOWORK", "off")
    .env("GOTOOLCHAIN", "local")
    .env("CGO_ENABLED", "1")
    .env("CGO_LDFLAGS", format!("-L{}", out.display()));
    run(&mut go, &mut log)?;
    ensure!(is_executable(&out.join(BIN)), "go build produced no binary");
    Ok(())
}

/// libfield_ffi under `target/release`, or `target/<triple>/release` when a Cargo config sets a
/// build target.
fn built_lib(target: &Path) -> Option<PathBuf> {
    let mut dirs = vec![target.join("release")];
    dirs.extend(
        fs::read_dir(target)
            .ok()?
            .flatten()
            .map(|e| e.path().join("release")),
    );
    dirs.iter().find_map(|dir| {
        ["libfield_ffi.so", "libfield_ffi.dylib"]
            .iter()
            .map(|lib| dir.join(lib))
            .find(|lib| lib.is_file())
    })
}

fn run(cmd: &mut Command, log: &mut fs::File) -> Result<()> {
    writeln!(log, "$ {cmd:?}")?;
    let status = cmd
        .stdin(Stdio::null())
        .stdout(log.try_clone()?)
        .stderr(log.try_clone()?)
        .status()
        .with_context(|| format!("running {:?}", cmd.get_program()))?;
    ensure!(
        status.success(),
        "{:?} failed ({status})",
        cmd.get_program()
    );
    Ok(())
}

/// The workspace manifest with field-ffi as its only member.
fn cut_workspace(manifest: &str) -> Result<String> {
    let mut members = 0;
    let lines: Vec<&str> = manifest
        .lines()
        .filter(|l| !l.starts_with("default-members = "))
        .map(|l| {
            if l.starts_with("members = [") && l.trim_end().ends_with(']') {
                members += 1;
                r#"members = ["gnark/field-ffi"]"#
            } else {
                l
            }
        })
        .collect();
    ensure!(
        members == 1,
        "unexpected workspace members in Pico's Cargo.toml"
    );
    Ok(lines.join("\n") + "\n")
}

fn toolchain_channel(root: &Path) -> Option<String> {
    let text = ["rust-toolchain.toml", "rust-toolchain"]
        .iter()
        .find_map(|f| fs::read_to_string(root.join(f)).ok())?;
    text.lines().find_map(|l| {
        let v = l.trim().strip_prefix("channel")?.trim().strip_prefix('=')?;
        Some(v.trim().trim_matches('"').to_string())
    })
}

/// `cargo` as the build runs it: with the Rust toolchain that the toolchain file of `root` names,
/// whatever rustup would choose in the directory this process stands in.
fn cargo(root: &Path) -> Command {
    let mut cargo = Command::new("cargo");
    cargo.env_remove("RUSTUP_TOOLCHAIN");
    if let Some(channel) = toolchain_channel(root) {
        cargo.env("RUSTUP_TOOLCHAIN", channel);
    }
    cargo
}

/// What is wrong with `cargo`, a command from [`cargo`]; `None` if it runs. A cargo that is there
/// and fails, as rustup's does without a toolchain to run, is reported with its own error.
fn cargo_missing(mut cargo: Command) -> Option<String> {
    let out = match cargo.arg("--version").stdin(Stdio::null()).output() {
        Ok(out) if out.status.success() => return None,
        Ok(out) => out,
        Err(_) => return Some("cargo (`cargo` is not on PATH)".into()),
    };
    let said = String::from_utf8_lossy(&out.stderr);
    let mut lines = said.lines().map(str::trim).filter(|l| !l.is_empty());
    let first = lines.clone().next();
    let error = lines.find(|l| l.starts_with("error")).or(first);
    Some(format!(
        "a working cargo (`cargo` was found, and `cargo --version` failed: {})",
        error.map_or(out.status.to_string(), str::to_string)
    ))
}

/// Name every missing build tool at once.
fn check_tools(root: &Path) -> Result<()> {
    let version = |prog: &str, arg: &str| {
        Command::new(prog)
            .arg(arg)
            .stdin(Stdio::null())
            .stderr(Stdio::null())
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
    };
    let mut missing = Vec::new();
    match version("go", "version").as_deref().map(go_version) {
        Some(Some(v)) if v >= (1, 24) => {}
        Some(found) => missing.push(format!(
            "Go 1.24 or later (found {})",
            found.map_or("an unknown version".into(), |(a, b)| format!("go{a}.{b}"))
        )),
        None => missing.push("Go 1.24 or later (`go` is not on PATH)".into()),
    }
    // Like Go, take the first word of $CC as the compiler.
    let cc = std::env::var("CC").unwrap_or_default();
    let cc = cc.split_whitespace().next().unwrap_or("cc");
    if version(cc, "--version").is_none() {
        missing.push(format!("a C compiler (`{cc}` is not on PATH)"));
    }
    missing.extend(cargo_missing(cargo(root)));
    if !missing.is_empty() {
        bail!(
            "--groth16 and --plonk need pico-gnark and none is configured. Building it needs {}. Install {}, {MANUAL}",
            missing.join(", "),
            if missing.len() == 1 { "it" } else { "them" }
        );
    }
    Ok(())
}

/// (major, minor) from `go version` output, e.g. "go version go1.24.7 linux/amd64".
fn go_version(out: &str) -> Option<(u32, u32)> {
    let v = out.split_whitespace().nth(2)?.strip_prefix("go")?;
    let mut parts = v.split(|c: char| !c.is_ascii_digit());
    Some((parts.next()?.parse().ok()?, parts.next()?.parse().ok()?))
}

fn copy_dir(from: &Path, to: &Path) -> Result<()> {
    fs::create_dir_all(to)?;
    for entry in fs::read_dir(from)? {
        let entry = entry?;
        if entry.file_name() == "target" {
            continue;
        }
        let kind = entry.file_type()?;
        if kind.is_dir() {
            copy_dir(&entry.path(), &to.join(entry.file_name()))?;
        } else if kind.is_file() {
            fs::copy(entry.path(), to.join(entry.file_name()))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fake_source(root: &Path) {
        fs::create_dir_all(root.join("gnark/field-ffi/src")).unwrap();
        fs::create_dir_all(root.join("gnark/sdk/main")).unwrap();
        fs::write(root.join("Cargo.toml"), "[workspace]\n").unwrap();
        fs::write(root.join("Cargo.lock"), "lock").unwrap();
        fs::write(root.join("gnark/sdk/main/main.go"), "package main").unwrap();
        fs::write(root.join("gnark/field-ffi/src/lib.rs"), "").unwrap();
    }

    #[test]
    fn source_key_follows_sources_only() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        fake_source(root);
        let base = source_key(root).unwrap();
        assert_eq!(base.len(), 32);
        // Build outputs, hidden files and files outside the build inputs do not count.
        fs::create_dir_all(root.join("gnark/field-ffi/target")).unwrap();
        fs::write(root.join("gnark/field-ffi/target/x"), "x").unwrap();
        fs::write(root.join("gnark/.DS_Store"), "x").unwrap();
        fs::write(root.join("README.md"), "x").unwrap();
        assert_eq!(source_key(root).unwrap(), base);
        for file in [
            "gnark/sdk/main/main.go",
            "gnark/field-ffi/src/lib.rs",
            "Cargo.lock",
            "Cargo.toml",
        ] {
            let old = fs::read(root.join(file)).unwrap();
            fs::write(root.join(file), b"changed").unwrap();
            assert_ne!(source_key(root).unwrap(), base, "{file}");
            fs::write(root.join(file), old).unwrap();
        }
        fs::write(root.join("gnark/new.go"), "").unwrap();
        assert_ne!(source_key(root).unwrap(), base);
        fs::remove_file(root.join("gnark/new.go")).unwrap();
        fs::write(root.join("rust-toolchain"), "x").unwrap();
        assert_ne!(source_key(root).unwrap(), base);
    }

    #[test]
    fn never_builds_from_a_source_anyone_can_write() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("pico");
        fake_source(&root);
        fs::set_permissions(root.join("gnark"), fs::Permissions::from_mode(0o777)).unwrap();
        let e = find_or_build(&root, &tmp.path().join("cache")).unwrap_err();
        assert!(format!("{e:#}").contains("writable by every user"), "{e:#}");
        assert!(!tmp.path().join("cache/gnark").exists());
    }

    #[test]
    fn workspace_is_cut_to_field_ffi() {
        let cut = cut_workspace(
            "[workspace]\nmembers = [\"vm\", \"gnark/field-ffi\"]\ndefault-members = [\"vm\"]\n[x]\n",
        )
        .unwrap();
        assert_eq!(cut, "[workspace]\nmembers = [\"gnark/field-ffi\"]\n[x]\n");
        assert!(cut_workspace("[workspace]\nmembers = [\n  \"vm\",\n]\n").is_err());
    }

    #[test]
    fn finds_the_library_with_or_without_a_build_target() {
        let tmp = tempfile::tempdir().unwrap();
        let target = tmp.path();
        assert_eq!(built_lib(target), None);
        let cross = target.join("x86_64-unknown-linux-gnu/release/libfield_ffi.so");
        fs::create_dir_all(cross.parent().unwrap()).unwrap();
        fs::write(&cross, "").unwrap();
        assert_eq!(built_lib(target), Some(cross));
        let host = target.join("release/libfield_ffi.so");
        fs::create_dir_all(host.parent().unwrap()).unwrap();
        fs::write(&host, "").unwrap();
        assert_eq!(built_lib(target), Some(host));
    }

    #[test]
    fn cargo_is_checked_as_the_build_runs_it() {
        let tmp = tempfile::tempdir().unwrap();
        let (root, bin) = (tmp.path().join("pico"), tmp.path().join("bin"));
        fs::create_dir_all(&root).unwrap();
        fs::create_dir_all(&bin).unwrap();
        let missing = || {
            let mut cargo = cargo(&root);
            cargo.env("PATH", &bin);
            cargo_missing(cargo)
        };
        assert_eq!(
            missing().as_deref(),
            Some("cargo (`cargo` is not on PATH)"),
            "no cargo"
        );
        // rustup's cargo where no default toolchain is set: it runs only when told which.
        let stand_in = crate::plonk::tests::stand_in;
        let body = "[ \"$RUSTUP_TOOLCHAIN\" = nightly-2000-01-01 ] && echo cargo 1.0.0 && exit 0\n\
                    echo >&2\necho info: looking >&2\n\
                    echo 'error: no toolchain is chosen' >&2\necho help: choose one >&2\nexit 1\n";
        stand_in(&bin.join("cargo"), body);
        let failed = |why: &str| {
            Some(format!(
                "a working cargo (`cargo` was found, and `cargo --version` failed: {why})"
            ))
        };
        assert_eq!(missing(), failed("error: no toolchain is chosen"));
        let toolchain = "[toolchain]\nchannel = \"nightly-2000-01-01\"\n";
        fs::write(root.join("rust-toolchain"), toolchain).unwrap();
        assert_eq!(missing(), None);
        // One that fails with the toolchain too, with an error of its own or without a word.
        stand_in(&bin.join("cargo"), "echo broken >&2\nexit 1\n");
        assert_eq!(missing(), failed("broken"));
        stand_in(&bin.join("cargo"), "exit 3\n");
        assert_eq!(missing(), failed("exit status: 3"));
    }

    #[test]
    fn reads_tool_versions() {
        assert_eq!(go_version("go version go1.24.7 linux/amd64"), Some((1, 24)));
        assert_eq!(go_version("go version go1.25 darwin/arm64"), Some((1, 25)));
        assert_eq!(go_version("go version go1.9rc1 x"), Some((1, 9)));
        assert_eq!(go_version("nonsense"), None);
        let tmp = tempfile::tempdir().unwrap();
        fs::write(
            tmp.path().join("rust-toolchain"),
            "[toolchain]\nchannel = \"nightly-2026-09-27\"\n",
        )
        .unwrap();
        assert_eq!(
            toolchain_channel(tmp.path()).as_deref(),
            Some("nightly-2026-09-27")
        );
    }
}
