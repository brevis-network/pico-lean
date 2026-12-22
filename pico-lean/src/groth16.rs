//! Optional gnark backend. Only the final proof crosses from private staging to public/.
//! Verification constructs its own inputs.json and never mounts the prover's directory.

use std::{
    env, fs,
    os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use anyhow::{bail, ensure, Context, Result};
use pico_prover::{EvmBundle, WRAP_CONSTRAINTS_FILE, WRAP_WITNESS_FILE};

use crate::{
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
        match (env::var_os("PICO_GNARK_BIN"), env::var_os("PICO_GNARK_IMAGE")) {
            (Some(bin), None) => {
                let bin = PathBuf::from(bin).canonicalize().context("cannot locate PICO_GNARK_BIN")?;
                ensure!(bin.is_file() && bin.metadata()?.permissions().mode() & 0o111 != 0,
                    "PICO_GNARK_BIN must be an executable file");
                Ok(Self::Binary(bin))
            }
            (None, Some(image)) => {
                let image = image.into_string().map_err(|_| anyhow::anyhow!("invalid PICO_GNARK_IMAGE"))?;
                ensure!(!image.is_empty() && !image.starts_with('-'), "invalid PICO_GNARK_IMAGE");
                Ok(Self::Docker(image))
            }
            _ => bail!("--groth16 needs exactly one of PICO_GNARK_BIN (path to pico-gnark) or PICO_GNARK_IMAGE (trusted Docker image)"),
        }
    }

    /// Use relative work files in both backends. Mount only the private scratch directory
    /// and, for proving, the setup directory (read-only unless creating test keys).
    fn command(&self, work: &Path, keys: Option<(&Path, bool)>) -> Result<(Command, PathBuf)> {
        let (mut cmd, key_dir) = match self {
            Self::Binary(bin) => {
                let mut cmd = Command::new(bin);
                cmd.current_dir(work);
                (cmd, keys.map(|(dir, _)| dir.to_owned()).unwrap_or_default())
            }
            Self::Docker(image) => {
                let owner = work.metadata()?;
                let mut cmd = Command::new("docker");
                cmd.args(["run", "--rm", "--network=none", "--user"])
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
        if !output.status.success()
            || !String::from_utf8_lossy(&output.stdout)
                .lines()
                .any(|line| line.trim() == "proof verified")
        {
            return Err(Failure::ProofRejected(format!(
                "gnark verify failed ({})",
                output.status
            )));
        }
        Ok(())
    }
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
