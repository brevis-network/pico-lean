//! Optional gnark backend. Only the final proof crosses from private staging to public/.
//! Verification constructs its own inputs.json and never mounts the prover's directory.

use std::{
    env,
    ffi::OsString,
    fs,
    os::unix::fs::{DirBuilderExt, MetadataExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use anyhow::{bail, ensure, Context, Result};
use pico_prover::{EvmBundle, WRAP_CONSTRAINTS_FILE, WRAP_WITNESS_FILE};

use crate::{
    gnark_build,
    layout::{Layout, GROTH16_PROOF},
    verify::Failure,
    vkey::vkey_hash_bn254,
};

pub struct Options {
    pub keys: PathBuf,
    pub setup: bool,
}

pub struct Plan {
    runner: Runner,
    keys: PathBuf,
    setup: bool,
}

// Two Pico revisions can have the same guest id but different recursion whitelists.
// Fail before proving. gnark still checks the actual circuit against the manifest.
fn check_setup_root(keys: &Path) -> Result<()> {
    #[derive(serde::Deserialize)]
    struct Manifest {
        vk_root: [u32; 8],
    }
    let manifest: Manifest =
        serde_json::from_reader(fs::File::open(keys.join("manifest.json"))?)
            .context("invalid Groth16 manifest.json (expected an eight-word vk_root)")?;
    ensure!(
        manifest.vk_root == pico_verifier::hash::digest_to_u32s(&pico_verifier::shipped_vk_root()),
        "Groth16 keys target a different Pico whitelist. Use --keys for this Pico revision"
    );
    Ok(())
}

impl Options {
    /// Refuse configuration errors before doing any expensive work. --setup creates its
    /// directory exclusively at the point of use, even if another prover raced this check.
    pub fn prepare(self, public: &Path) -> Result<Plan> {
        let keys = if self.setup {
            ensure!(
                !self.keys.try_exists()?,
                "--setup requires a new --keys directory"
            );
            let name = self.keys.file_name().context("invalid --keys directory")?;
            let parent = self.keys.parent().unwrap_or(Path::new(""));
            let parent = if parent.as_os_str().is_empty() {
                Path::new(".")
            } else {
                parent
            };
            parent
                .canonicalize()
                .context("the parent of --keys must exist")?
                .join(name)
        } else {
            for name in ["pk", "vk", "ccs", "manifest.json"] {
                ensure!(
                    self.keys.join(name).is_file(),
                    "missing {name} in --keys (use --setup only for tests)"
                );
            }
            self.keys.canonicalize()?
        };
        ensure!(
            !keys.starts_with(public.canonicalize()?),
            "--keys must be outside public/"
        );
        if !self.setup {
            check_setup_root(&keys)?;
        }
        ensure!(
            fs::read_dir(public)?.next().is_none(),
            "use a clean output directory for --groth16"
        );
        if self.setup {
            eprintln!("WARNING: --setup generates local test keys. A verifier must never trust a prover's setup.");
        }
        Ok(Plan {
            runner: Runner::from_env()?,
            keys,
            setup: self.setup,
        })
    }
}

impl Plan {
    pub fn prove(
        self,
        bundle: EvmBundle,
        out: &Layout,
        vkey: &str,
        committed: &[u8],
    ) -> Result<Vec<u8>> {
        let tmp = tempfile::Builder::new()
            .prefix("wrap-")
            .tempdir_in(&out.private)?;
        let work = tmp.path().canonicalize()?;
        bundle.write_to(&work)?;
        drop(bundle);
        let action = if self.setup {
            fs::DirBuilder::new()
                .mode(0o700)
                .create(&self.keys)
                .context("creating a new --keys directory")?;
            "setupAndProve"
        } else {
            "prove"
        };
        let (mut cmd, keys) = self.runner.command(&work, Some((&self.keys, self.setup)))?;
        cmd.args([
            "-cmd",
            action,
            "-constraints",
            WRAP_CONSTRAINTS_FILE,
            "-witness",
            WRAP_WITNESS_FILE,
            "-proof",
            GROTH16_PROOF,
        ]);
        for (flag, name) in [
            ("-pk", "pk"),
            ("-vk", "vk"),
            ("-ccs", "ccs"),
            ("-manifest", "manifest.json"),
            ("-sol", "Groth16Verifier.sol"),
        ] {
            cmd.arg(flag).arg(keys.join(name));
        }
        let log = out.private("gnark.log");
        let file = fs::File::create(&log)?;
        eprintln!("gnark {action} (private log in {})", log.display());
        let status = cmd
            .stdout(file.try_clone()?)
            .stderr(file)
            .status()
            .context("running gnark")?;
        ensure!(
            status.success(),
            "gnark {action} failed ({status}), see {} (private)",
            log.display()
        );
        let proof = fs::read(work.join(GROTH16_PROOF)).context("gnark did not write proof.data")?;
        // Check the exact file we are about to release against the same inputs as a verifier.
        self.runner
            .verify(&self.keys.join("vk"), &proof, vkey, committed)
            .map_err(|e| anyhow::anyhow!("checking fresh Groth16 proof: {e}"))?;
        Ok(proof)
    }
}

/// The verifier supplies both trust anchors. The statement bytes are checked separately by
/// verify::judge, exactly as for COMPRESS.
pub fn verify(
    public: &Path,
    vk: &Path,
    proof: &[u8],
    vkey: &str,
    committed: &[u8],
) -> Result<(), Failure> {
    let vk = vk.canonicalize().context("cannot open --groth16-vk")?;
    if vk.starts_with(public.canonicalize()?) {
        return Err(anyhow::anyhow!(
            "supply --groth16-vk from a trusted source outside the proof directory"
        )
        .into());
    }
    Runner::from_env()?.verify(&vk, proof, vkey, committed)
}

enum Runner {
    Binary(PathBuf),
    Docker(String),
}

impl Runner {
    fn from_env() -> Result<Self> {
        Self::select(
            env::var_os("PICO_GNARK_BIN"),
            env::var_os("PICO_GNARK_IMAGE"),
            env::var_os("PATH"),
            gnark_build::pico_source(),
            crate::public::cache_dir,
        )
    }

    /// An explicit PICO_GNARK_BIN or PICO_GNARK_IMAGE, else `pico-gnark` on PATH, else the cached
    /// build from the linked Pico source, built on first use. Docker is never chosen implicitly.
    fn select(
        bin: Option<OsString>,
        image: Option<OsString>,
        path: Option<OsString>,
        source: Option<&Path>,
        cache: impl FnOnce() -> Result<PathBuf>,
    ) -> Result<Self> {
        match (bin, image) {
            (Some(bin), None) => {
                let bin = PathBuf::from(bin)
                    .canonicalize()
                    .context("cannot locate PICO_GNARK_BIN")?;
                ensure!(
                    gnark_build::is_executable(&bin),
                    "PICO_GNARK_BIN must be an executable file"
                );
                Ok(Self::Binary(bin))
            }
            (None, Some(image)) => {
                let image = image
                    .into_string()
                    .map_err(|_| anyhow::anyhow!("invalid PICO_GNARK_IMAGE"))?;
                ensure!(
                    !image.is_empty() && !image.starts_with('-'),
                    "invalid PICO_GNARK_IMAGE"
                );
                Ok(Self::Docker(image))
            }
            (Some(_), Some(_)) => bail!("set only one of PICO_GNARK_BIN and PICO_GNARK_IMAGE"),
            (None, None) => {
                if let Some(bin) = gnark_build::on_path(path.as_deref()) {
                    return Ok(Self::Binary(bin.canonicalize()?));
                }
                let source = source.filter(|s| s.join("gnark").is_dir()).with_context(|| {
                    format!(
                        "--groth16 needs pico-gnark: none on PATH, and the Pico source this pico-lean was built from is {}. \
                         Set PICO_GNARK_BIN (path to pico-gnark) or PICO_GNARK_IMAGE (trusted Docker image)",
                        source.map_or("unknown".into(), |s| format!("missing ({})", s.display()))
                    )
                })?;
                Ok(Self::Binary(gnark_build::find_or_build(source, &cache()?)?))
            }
        }
    }

    /// Use relative work files in both backends. Mount only the private scratch directory
    /// and, for proving, the setup directory (read-only unless creating test keys).
    fn command(&self, work: &Path, keys: Option<(&Path, bool)>) -> Result<(Command, PathBuf)> {
        let (mut cmd, key_dir) = match self {
            Self::Binary(bin) => {
                let mut cmd = Command::new(bin);
                cmd.current_dir(work);
                // Load a field library shipped next to the binary without user setup.
                let var = if cfg!(target_os = "macos") {
                    "DYLD_LIBRARY_PATH"
                } else {
                    "LD_LIBRARY_PATH"
                };
                let dirs = bin.parent().map(Path::to_path_buf).into_iter();
                let old = env::var_os(var).unwrap_or_default();
                let old = env::split_paths(&old).filter(|d| !d.as_os_str().is_empty());
                cmd.env(var, env::join_paths(dirs.chain(old))?);
                (cmd, keys.map(|(dir, _)| dir.to_owned()).unwrap_or_default())
            }
            Self::Docker(image) => {
                let owner = work.metadata()?;
                let mut cmd = Command::new("docker");
                cmd.args(["run", "--rm", "--pull=never", "--network=none", "--user"])
                    .arg(format!("{}:{}", owner.uid(), owner.gid()))
                    .args(["--workdir", "/work", "--volume"])
                    .arg(volume(work, "/work", false)?);
                if let Some((dir, setup)) = keys {
                    cmd.arg("--volume").arg(volume(dir, "/keys", !setup)?);
                }
                cmd.arg(image);
                (cmd, PathBuf::from("/keys"))
            }
        };
        cmd.stdin(Stdio::null())
            .env_remove("PICO_GNARK_ALLOW_UNPINNED_SETUP");
        Ok((cmd, key_dir))
    }

    fn verify(&self, vk: &Path, proof: &[u8], vkey: &str, committed: &[u8]) -> Result<(), Failure> {
        let scratch = crate::public::scratch_dir()?;
        let dir = scratch.path().canonicalize()?;
        fs::copy(vk, dir.join("vk")).context("reading the trusted Groth16 verifying key")?;
        fs::write(dir.join(GROTH16_PROOF), proof)?;
        let inputs = serde_json::json!({
            "riscvVKey": vkey_hash_bn254(vkey)?,
            "publicValues": format!("0x{}", hex::encode(committed)),
        });
        fs::write(dir.join("inputs.json"), serde_json::to_vec(&inputs)?)?;
        let (mut cmd, _) = self.command(&dir, None)?;
        let output = cmd
            .args([
                "-cmd",
                "verify",
                "-vk",
                "vk",
                "-proof",
                GROTH16_PROOF,
                "-inputs",
                "inputs.json",
            ])
            .output()
            .context("running gnark verify")?;
        verify_outcome(
            output.status.code(),
            &String::from_utf8_lossy(&output.stdout),
            &String::from_utf8_lossy(&output.stderr),
        )
    }
}

/// What a `pico-gnark -cmd verify` run means for the verifier. The CLI prints "proof verified" on
/// success; a failed verify is one line "failed to koalabear: fail to verify: <error>" and exit 1.
/// Only an error about the proof itself (its encoding, its public inputs, the pairing check) rejects the
/// proof (exit 4); a key or inputs file it cannot read, or a backend that did not run (Docker's
/// 125-127, a missing binary, a crash), means it could not verify (exit 1).
fn verify_outcome(code: Option<i32>, stdout: &str, stderr: &str) -> Result<(), Failure> {
    const PREFIX: &str = "failed to koalabear: fail to verify: ";
    if code == Some(0) && stdout.lines().any(|l| l.trim() == "proof verified") {
        return Ok(());
    }
    let reported = stdout.lines().find_map(|l| l.trim().strip_prefix(PREFIX));
    match (code, reported) {
        (Some(1), Some(e))
            if ![
                "failed to read the verifying key",
                "failed to read the inputs",
                "verify needs -inputs",
            ]
            .iter()
            .any(|p| e.starts_with(p))
                && !e.contains("is not an inputs.json") =>
        {
            Err(Failure::ProofRejected(format!("gnark verify: {}", clip(e))))
        }
        (_, Some(e)) => Err(anyhow::anyhow!("gnark verify could not run: {}", clip(e)).into()),
        (Some(c), None) => Err(anyhow::anyhow!(
            "gnark verify could not run (exit code {c}){}",
            stderr_hint(stderr)
        )
        .into()),
        (None, None) => Err(anyhow::anyhow!(
            "gnark verify was killed by a signal{}",
            stderr_hint(stderr)
        )
        .into()),
    }
}

/// The line that says why the backend did not run: Docker's "docker: ..." error (its last line is
/// only a usage hint), else the last line.
fn stderr_hint(stderr: &str) -> String {
    let mut lines = stderr.lines().map(str::trim).filter(|l| !l.is_empty());
    let line = lines
        .clone()
        .find(|l| l.starts_with("docker: "))
        .or_else(|| lines.next_back());
    line.map(|l| format!(": {}", clip(l))).unwrap_or_default()
}

/// A gnark output line, cut short and without control characters: gnark quotes proof fields,
/// which the prover chooses.
fn clip(line: &str) -> String {
    line.chars()
        .take(300)
        .map(|c| if c.is_control() { '?' } else { c })
        .collect()
}

fn volume(path: &Path, guest: &str, read_only: bool) -> Result<String> {
    let path = path.to_str().context("Docker requires UTF-8 paths")?;
    ensure!(!path.contains(':'), "Docker volume path contains a colon");
    Ok(format!(
        "{path}:{guest}:{}",
        if read_only { "ro" } else { "rw" }
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reuse_requires_a_matching_whitelist_before_proving() {
        let tmp = tempfile::tempdir().unwrap();
        let path = tmp.path().join("manifest.json");
        let mut root = pico_verifier::hash::digest_to_u32s(&pico_verifier::shipped_vk_root());
        let manifest = |vk_root| serde_json::json!({"vk_root": vk_root, "nb_public_inputs": 2});
        fs::write(&path, manifest(root).to_string()).unwrap();
        check_setup_root(tmp.path()).unwrap();
        root[0] ^= 1;
        fs::write(&path, manifest(root).to_string()).unwrap();
        assert!(check_setup_root(tmp.path()).is_err());
        for bad in ["{}", r#"{"vk_root":[1]}"#, "invalid"] {
            fs::write(&path, bad).unwrap();
            assert!(check_setup_root(tmp.path()).is_err());
        }
    }

    #[test]
    fn setup_never_overwrites_or_publishes_keys() {
        let tmp = tempfile::tempdir().unwrap();
        let out = Layout::new(tmp.path());
        out.create().unwrap();
        let keys = tmp.path().join("keys");
        fs::create_dir(&keys).unwrap();
        fs::write(keys.join("vk"), "original").unwrap();
        for (path, reason) in [
            (keys.clone(), "new --keys"),
            (out.public("keys"), "outside public/"),
        ] {
            let err = Options {
                keys: path,
                setup: true,
            }
            .prepare(&out.public)
            .err()
            .unwrap();
            assert!(err.to_string().contains(reason), "{err}");
        }
        assert_eq!(fs::read(keys.join("vk")).unwrap(), b"original");
        assert!(!out.public("keys").exists());
    }

    #[test]
    fn verifier_refuses_a_vk_from_public_even_through_a_symlink() {
        let tmp = tempfile::tempdir().unwrap();
        let out = Layout::new(tmp.path());
        out.create().unwrap();
        fs::write(out.public("vk"), "untrusted").unwrap();
        let link = tmp.path().join("vk");
        std::os::unix::fs::symlink(out.public("vk"), &link).unwrap();
        let err = verify(&out.public, &link, &[], "", &[]).unwrap_err();
        assert!(
            err.to_string().contains("outside the proof directory"),
            "{err}"
        );
    }

    #[test]
    fn only_a_proof_gnark_rejects_is_exit_4() {
        let code = |c: Option<i32>, out: &str| match verify_outcome(c, out, "") {
            Ok(()) => 0,
            Err(f) => f.exit_code(),
        };
        // Real `pico-gnark -cmd verify` output (stdout, exit code).
        let ok = "\x1b[90m02:22:32\x1b[0m DBG verifier done backend=groth16 curve=bn254\nproof verified\n";
        assert_eq!(code(Some(0), ok), 0);
        let long = format!(
            "failed to koalabear: fail to verify: field 0: \"\x1b[2J{}\" is not hex\n",
            "z".repeat(10_000)
        );
        match verify_outcome(Some(1), &long, "") {
            Err(Failure::ProofRejected(e)) => {
                assert!(e.len() < 400 && !e.contains('\x1b'), "{e:?}")
            }
            other => panic!("{other:?}"),
        }
        for out in [
            // A verifying key of another circuit: the pairing check fails.
            "failed to koalabear: fail to verify: proof rejected\n",
            // A tampered proof file.
            "failed to koalabear: fail to verify: field 6: \"0x0af1-0x030e\" is not a 0x-prefixed 32-byte word\n",
            // A proof for another program.
            "failed to koalabear: fail to verify: the proof file's public input 0 (the program vkey) is not the one computed from the inputs\n",
        ] {
            assert_eq!(code(Some(1), out), 4, "{out}");
        }
        for (c, out) in [
            // A corrupt verifying key file.
            (
                Some(1),
                "failed to koalabear: fail to verify: failed to read the verifying key: read field 0: invalid fp.Element encoding\n",
            ),
            (
                Some(1),
                "failed to koalabear: fail to verify: failed to read the inputs: no such file\n",
            ),
            (Some(125), "docker: Error response from daemon\n"),
            (Some(127), ""),
            (Some(2), "failed to koalabear: fail to verify: proof rejected\n"),
            (None, ""),
            (Some(0), ""),
        ] {
            assert_eq!(code(c, out), 1, "{c:?} {out}");
        }
    }

    fn executable(path: &Path) -> PathBuf {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, "#!/bin/sh\n").unwrap();
        fs::set_permissions(path, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
        path.canonicalize().unwrap()
    }

    #[test]
    fn backend_resolution_order() {
        let tmp = tempfile::tempdir().unwrap();
        // Canonical: macOS links /var to /private/var, and the helpers return canonical paths.
        let t = &tmp.path().canonicalize().unwrap();
        let explicit = executable(&t.join("explicit/pico-gnark"));
        let on_path = executable(&t.join("bin/pico-gnark"));
        fs::create_dir(t.join("empty")).unwrap();
        // The first PATH entry holds a non-executable pico-gnark, which is skipped.
        fs::write(t.join("empty/pico-gnark"), "").unwrap();
        let path = Some(env::join_paths([t.join("empty"), t.join("bin")]).unwrap());
        let no_cache = || -> Result<PathBuf> { panic!("cache must not be consulted") };
        let bin = |r: Result<Runner>| match r.unwrap() {
            Runner::Binary(b) => b,
            Runner::Docker(_) => panic!("unexpected Docker"),
        };

        // Explicit settings win and behave as before.
        let pick = Runner::select(
            Some(explicit.clone().into()),
            None,
            path.clone(),
            None,
            no_cache,
        );
        assert_eq!(bin(pick), explicit);
        let image = Runner::select(None, Some("img".into()), path.clone(), None, no_cache).unwrap();
        assert!(matches!(image, Runner::Docker(i) if i == "img"));
        let both = Runner::select(
            Some(explicit.into()),
            Some("img".into()),
            path.clone(),
            None,
            no_cache,
        );
        assert!(both.err().unwrap().to_string().contains("only one"));
        let missing = Runner::select(Some(t.join("nope").into()), None, None, None, no_cache);
        assert!(missing.is_err());

        // Then PATH.
        assert_eq!(
            bin(Runner::select(None, None, path, None, no_cache)),
            on_path
        );

        // Then the cache for the linked source; never Docker, never a relative PATH entry.
        let src = t.join("pico");
        fs::create_dir_all(src.join("gnark/sdk/main")).unwrap();
        fs::write(src.join("gnark/sdk/main/main.go"), "package main").unwrap();
        let cache = t.join("cache");
        let cached = executable(&gnark_build::cached(
            &cache,
            &gnark_build::source_key(&src).unwrap(),
        ));
        let rel = Some(OsString::from("explicit"));
        let pick = Runner::select(None, None, rel, Some(&src), || Ok(cache.clone()));
        assert_eq!(bin(pick), cached);

        // Nothing to find and no known source: name the manual options.
        let none = Runner::select(None, None, None, None, no_cache)
            .err()
            .unwrap()
            .to_string();
        assert!(
            none.contains("PICO_GNARK_BIN") && none.contains("unknown"),
            "{none}"
        );
        let gone = Runner::select(None, None, None, Some(&t.join("moved")), no_cache);
        assert!(gone.err().unwrap().to_string().contains("missing"));
    }

    #[test]
    fn binary_finds_its_own_libraries() {
        let runner = Runner::Binary(PathBuf::from("/opt/gnark/pico-gnark"));
        let (cmd, _) = runner.command(Path::new("/"), None).unwrap();
        let var = if cfg!(target_os = "macos") {
            "DYLD_LIBRARY_PATH"
        } else {
            "LD_LIBRARY_PATH"
        };
        let value = cmd
            .get_envs()
            .find(|(k, _)| *k == var)
            .and_then(|(_, v)| v)
            .unwrap();
        let dirs: Vec<_> = env::split_paths(value).collect();
        assert_eq!(dirs[0], Path::new("/opt/gnark"));
        assert!(dirs.iter().all(|d| !d.as_os_str().is_empty()), "{dirs:?}");
    }

    #[test]
    fn a_backend_that_did_not_run_says_why() {
        // Real `docker run` stderr for an image that is neither local nor pullable (exit 125).
        let docker = "Unable to find image 'pico-gnark:missing' locally\n\
            docker: Error response from daemon: pull access denied for pico-gnark\n\n\
            Run 'docker run --help' for more information\n";
        let err = verify_outcome(Some(125), "", docker).unwrap_err();
        assert_eq!(err.exit_code(), 1);
        assert!(
            err.to_string().ends_with(
                "(exit code 125): docker: Error response from daemon: pull access denied for pico-gnark"
            ),
            "{err}"
        );
        let err =
            verify_outcome(Some(1), "", "permission denied while trying to connect\n").unwrap_err();
        assert!(
            err.to_string()
                .ends_with("(exit code 1): permission denied while trying to connect"),
            "{err}"
        );
        let err = verify_outcome(Some(127), "", "").unwrap_err();
        assert!(err.to_string().ends_with("(exit code 127)"), "{err}");
    }

    #[test]
    fn docker_mounts_only_scratch_and_the_requested_keys() {
        let tmp = tempfile::tempdir().unwrap();
        let runner = Runner::Docker("local/pico-gnark".into());
        for setup in [true, false] {
            let (cmd, dir) = runner
                .command(tmp.path(), Some((Path::new("/trusted"), setup)))
                .unwrap();
            assert_eq!(dir, Path::new("/keys"));
            let args: Vec<_> = cmd.get_args().map(|s| s.to_str().unwrap()).collect();
            assert!(args.contains(&"--network=none"));
            assert!(args.contains(&"--pull=never"));
            assert!(args.contains(&if setup {
                "/trusted:/keys:rw"
            } else {
                "/trusted:/keys:ro"
            }));
        }
        let (cmd, _) = runner.command(tmp.path(), None).unwrap();
        assert_eq!(cmd.get_args().filter(|arg| *arg == "--volume").count(), 1);
    }
}
