//! Optional PLONK wrap: the same wrap circuit and gnark backend as groth16.rs, with keys computed
//! from a public SRS instead of a setup of the circuit's own.
//!
//! The backend choice, the Docker arguments and the reading of a verify run are groth16.rs's,
//! used from here. The staging rule ("only the final proof crosses from private staging to
//! public/") is the same as there and is written out again in `Plan::run`: a change to it has
//! to be made in both files. What is PLONK's own is in this file: the SRS directory, which keys
//! are test keys, and the check that the backend is one whose PLONK prover makes zero-knowledge
//! proofs.

use std::{
    fs,
    os::unix::fs::DirBuilderExt,
    path::{Path, PathBuf},
};

use anyhow::{bail, ensure, Context, Result};
use pico_prover::{WRAP_CONSTRAINTS_FILE, WRAP_WITNESS_FILE};

use crate::{
    groth16::{self, Extra, Runner, VerifyAs},
    layout::{Layout, PLONK_PROOF, WRAP_STAGING},
    verify::Failure,
};

/// What the gnark process of the PLONK wrap needs at its peak, in GiB: 55 to 69 measured on the
/// wrap circuit of a 2^25 domain, the highest in a run that also made the keys. It runs after
/// the Pico proof, in a process of its own.
pub const PROVER_PEAK_GIB: u64 = 69;

/// What pico-lean itself still holds while gnark runs, in GiB: 13 measured after a CPU proof.
pub const HELD_BESIDE_GIB: u64 = 13;

pub struct Options {
    pub keys: PathBuf,
    pub setup: bool,
    /// With --setup: the SRS directory the keys are made from.
    pub srs: Option<PathBuf>,
}

pub struct Plan {
    runner: Runner,
    keys: PathBuf,
    setup: bool,
    srs: Option<PathBuf>,
    /// Keys from the unsafe test SRS: gnark's verifier takes them only when told to.
    test_keys: bool,
}

/// SHA-256 of the `vk` that a setup from the Ignition SRS writes for this build: for the wrap
/// circuit of the pinned Pico's whitelist. A setup samples nothing, so everyone who makes the
/// key gets this file. `docs/wraps.md` publishes it, and a test holds the document to it.
const PUBLISHED_VK_SHA256: &str =
    "a4b6057c0893effb143962869da3941dcf0d1c4a781d66a1fb7b3b1037728bdc";

/// The whitelist root that [`PUBLISHED_VK_SHA256`] is the key for. A test holds the pinned
/// Pico's root to it, so that a move to a Pico with another whitelist does not keep the old
/// key. A wrap circuit that changed under the same root is not caught by it.
#[cfg(test)]
const PUBLISHED_FOR_VK_ROOT: [u32; 8] = [
    1339205353, 1686135030, 466217000, 104007347, 1733775948, 86643306, 1561702804, 828972564,
];

/// What the verifier trusts for a PLONK proof, from outside the proof directory.
pub struct Trust {
    pub vk: PathBuf,
    /// Which keys besides the published one are taken.
    pub accept: Accept,
}

/// The verifying keys a verifier takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Accept {
    /// The published key alone.
    Published,
    /// A key made from the unsafe test SRS as well: `--plonk-test-keys`.
    TestKeys,
    /// Any key over an SRS whose secret is not public: `--plonk-unpublished-key`.
    Unpublished,
}

/// Hold the verifying key, by its SHA-256 `sha256`, to the published one. A key over the
/// Ignition SRS can be another circuit's, and a proof under it then says nothing about the
/// guest: only the file's hash tells. Returns what the verifier is told of a key taken all the
/// same.
fn hold_to_the_published(sha256: &str, accept: Accept) -> Result<Option<String>> {
    match accept {
        _ if sha256 == PUBLISHED_VK_SHA256 => Ok(None),
        // The comparison is off, for any key: what the command says of a test key is the
        // stronger warning.
        Accept::TestKeys => Ok(None),
        Accept::Published => bail!(
            "the --plonk-vk file is not the verifying key published for this build (its SHA-256 \
             is {sha256}, the published one {PUBLISHED_VK_SHA256}): a key of another circuit \
             would accept proofs of something else. --plonk-test-keys accepts a key made from \
             the unsafe test SRS, for tests only; --plonk-unpublished-key accepts another key \
             on the word of whoever vouches for it"
        ),
        Accept::Unpublished => Ok(Some(format!(
            "warning: --plonk-unpublished-key: the verifying key is not the one published for \
             this build (its SHA-256 is {sha256}): the verdict rests on whoever vouches for \
             this key"
        ))),
    }
}

/// What `pico-gnark -cmd capabilities` prints for a build whose PLONK prover always asks for
/// statistical zero knowledge.
const CAPABILITY: &str = "capability: plonk-statistical-zk";

/// Whether the key set's manifest marks it as made from the unsafe test SRS.
fn manifest_test_only(keys: &Path) -> Result<bool> {
    #[derive(serde::Deserialize)]
    struct Manifest {
        #[serde(default)]
        test_only: bool,
    }
    let manifest: Manifest = serde_json::from_reader(fs::File::open(keys.join("manifest.json"))?)
        .context("invalid PLONK manifest.json")?;
    Ok(manifest.test_only)
}

/// Whether the SRS directory holds the unsafe test SRS, from its srs.json, with the two files it
/// names present. pico-gnark checks the files against that claim; this decides what the prover is
/// told, and finds a directory that is not an SRS before the proof instead of after it.
fn srs_is_unsafe(srs: &Path) -> Result<bool> {
    #[derive(serde::Deserialize)]
    struct Info {
        kind: String,
        canonical_file: String,
        lagrange_file: String,
    }
    let path = srs.join("srs.json");
    let info: Info = serde_json::from_reader(fs::File::open(&path).with_context(|| {
        format!(
            "--srs must be an SRS directory made by `pico-lean plonk-srs` (no `{}`)",
            path.display()
        )
    })?)
    .context("invalid srs.json")?;
    for name in [&info.canonical_file, &info.lagrange_file] {
        ensure!(
            Path::new(name)
                .file_name()
                .is_some_and(|n| n == name.as_str())
                && srs.join(name).is_file(),
            "--srs: `{}` names the file `{}`, which is not there",
            path.display(),
            name.escape_default()
        );
    }
    match info.kind.as_str() {
        "ignition-sealed" => Ok(false),
        "unsafe-test" => Ok(true),
        other => bail!(
            "--srs holds an SRS of unknown kind `{}`",
            other.escape_default()
        ),
    }
}

/// The backend pico-lean runs, held to what a PLONK wrap needs of it.
fn backend() -> Result<Runner> {
    let runner = Runner::from_env()?;
    require_plonk(&runner)?;
    Ok(runner)
}

/// Require a backend that has PLONK and whose prover always asks for statistical zero knowledge:
/// it says so itself, in answer to `-cmd capabilities`. A pico-gnark found on PATH, or given by
/// the user, may be one built before PLONK was added, and nothing else would notice a prover
/// without the option. It is asked before any proof is made, and again just before it is
/// given the witness.
fn require_plonk(runner: &Runner) -> Result<()> {
    let scratch = crate::public::scratch_dir()?;
    let (mut cmd, _) = runner_command(runner, &scratch.path().canonicalize()?)?;
    let output = cmd
        .args(["-cmd", "capabilities"])
        .output()
        .context("running gnark")?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    if output.status.success() && stdout.lines().any(|l| l.trim() == CAPABILITY) {
        return Ok(());
    }
    let which = match runner {
        Runner::Binary(bin) => format!("`{}`", bin.display()),
        Runner::Docker(image) => format!("the image `{image}`"),
    };
    // A pico-gnark without the command answers "unknown command"; one that did not run at all
    // (no such image, a missing library) leaves its reason on stderr.
    let answered = stdout.contains("failed to koalabear") || stdout.contains("capability: ");
    ensure!(
        answered,
        "the gnark backend {which} did not run ({}){}",
        output.status,
        groth16::stderr_hint(&String::from_utf8_lossy(&output.stderr))
    );
    bail!(
        "the gnark backend {which} cannot make the PLONK wrap: it does not report `{CAPABILITY}`. \
         It was built from a Pico without the PLONK wrap, or without its zero-knowledge option. \
         Use the pico-gnark of the Pico revision this pico-lean is built on: unset \
         PICO_GNARK_BIN and PICO_GNARK_IMAGE and take any other pico-gnark off PATH to have it \
         built, or rebuild the one you set"
    )
}

/// A run of the backend that sees one scratch directory and nothing else.
fn runner_command(runner: &Runner, work: &Path) -> Result<(std::process::Command, PathBuf)> {
    let (cmd, keys, _) = runner.command_with(work, None, &Extra::default())?;
    Ok((cmd, keys))
}

impl Options {
    /// Refuse configuration errors before doing any expensive work, as groth16.rs does: the key
    /// directory, the keys' proof system and whitelist, the SRS directory, and a backend that
    /// can do it.
    pub fn prepare(self, public: &Path) -> Result<Plan> {
        let keys = groth16::resolve_keys(
            &self.keys,
            self.setup,
            public,
            "make the keys once with --setup --srs",
        )?;
        // The SRS is public data, but it is the setup's input, not part of a proof.
        let srs = match (self.setup, &self.srs) {
            (true, Some(srs)) => {
                let srs = srs.canonicalize().context("cannot open --srs")?;
                ensure!(
                    !srs.starts_with(public.canonicalize()?),
                    "--srs must be outside public/"
                );
                // pico-gnark checks the files against srs.json, but whoever can write here
                // chooses what srs.json says, and it may name the unsafe test SRS.
                crate::safety::check_trusted_dir(&srs)
                    .context("not making keys from this --srs; use an SRS directory of your own")?;
                Some(srs)
            }
            (true, None) => bail!("--plonk --setup needs --srs"),
            (false, Some(_)) => bail!("--srs is the input of a PLONK --setup"),
            (false, None) => None,
        };
        let test_keys = match &srs {
            Some(srs) => srs_is_unsafe(srs)?,
            None => {
                groth16::check_setup_root(&keys, "PLONK")?;
                manifest_test_only(&keys)?
            }
        };
        let runner = backend()?;
        // What Docker would refuse to mount, found now and not after the proof.
        runner.require_mountable_work(public)?;
        if let Runner::Docker(_) = runner {
            groth16::volume(&keys, "/keys", !self.setup)?;
            if let Some(srs) = &srs {
                groth16::volume(srs, "/srs", true)?;
            }
        }
        if test_keys {
            eprintln!(
                "WARNING: these PLONK keys come from the unsafe test SRS, whose secret is public. \
                 Anyone can forge proofs for them, and a verifier refuses them unless it passes \
                 --plonk-test-keys."
            );
        }
        Ok(Plan {
            runner,
            keys,
            setup: self.setup,
            srs,
            test_keys,
        })
    }
}

impl Plan {
    pub fn prove(
        self,
        input: &Path,
        out: &Layout,
        vkey: &str,
        committed: &[u8],
    ) -> Result<Vec<u8>> {
        self.run(out, vkey, committed, |work| {
            crate::kept::stage_wrap_input(input, work)
        })
    }

    /// The backend run that is given the witness. It reaches the staging directory, the key
    /// directory (writable only for a setup) and the SRS directory of a setup, and has no
    /// network.
    fn proving_command(&self, work: &Path) -> Result<(std::process::Command, PathBuf, PathBuf)> {
        let extra = Extra {
            srs: self.srs.as_deref(),
            network: false,
        };
        self.runner
            .command_with(work, Some((&self.keys, self.setup)), &extra)
    }

    /// `prove`, with the wrap files written by `stage` into the staging directory it is given.
    fn run(
        self,
        out: &Layout,
        vkey: &str,
        committed: &[u8],
        stage: impl FnOnce(&Path) -> Result<()>,
    ) -> Result<Vec<u8>> {
        // The backend answered for itself before the Pico proof, which can be hours ago, and a
        // path or an image tag can name another build by now. Ask the one that is about to be
        // given the witness.
        require_plonk(&self.runner)?;
        let tmp = tempfile::Builder::new()
            .prefix(WRAP_STAGING)
            .tempdir_in(&out.private)?;
        let work = tmp.path().canonicalize()?;
        stage(&work)?;
        let action = if self.setup {
            fs::DirBuilder::new()
                .mode(0o700)
                .create(&self.keys)
                .context("creating a new --keys directory")?;
            "setupAndProve"
        } else {
            "prove"
        };
        let (mut cmd, keys, srs) = self.proving_command(&work)?;
        cmd.args([
            "-system",
            "plonk",
            "-cmd",
            action,
            "-constraints",
            WRAP_CONSTRAINTS_FILE,
            "-witness",
            WRAP_WITNESS_FILE,
            "-proof",
            PLONK_PROOF,
        ]);
        for (flag, name) in [
            ("-pk", "pk"),
            ("-vk", "vk"),
            ("-ccs", "ccs"),
            ("-manifest", "manifest.json"),
        ] {
            cmd.arg(flag).arg(keys.join(name));
        }
        // The setup reads the SRS; proving with existing keys does not.
        if self.setup {
            cmd.arg("-srs").arg(srs);
        }
        let log = out.private("gnark.log");
        let file = fs::File::create(&log)?;
        eprintln!("gnark {action} (private log in {})", log.display());
        let ran = cmd.stdout(file.try_clone()?).stderr(file).status();
        if !ran.as_ref().is_ok_and(|status| status.success()) {
            groth16::forget_empty_setup(&self.keys, self.setup);
        }
        let status = ran.context("running gnark")?;
        ensure!(
            status.success(),
            "gnark {action} failed ({status}), see {} (private)",
            log.display()
        );
        let proof = fs::read(work.join(PLONK_PROOF)).context("gnark did not write proof.plonk")?;
        // Check the exact file we are about to release against the same inputs as a verifier.
        verify_with(
            &self.runner,
            &self.keys.join("vk"),
            self.test_keys,
            &proof,
            vkey,
            committed,
        )
        .map_err(|e| anyhow::anyhow!("checking fresh PLONK proof: {e}"))?;
        Ok(proof)
    }
}

/// `pico-lean plonk-srs`: make `dir` the SRS directory a PLONK `--setup` reads, with the gnark
/// backend the wrap itself runs. The Ignition SRS is downloaded and checked by pico-gnark; with
/// `unsafe_test` it is the test SRS, whose secret is public. No private data is involved, so
/// gnark's progress goes to the terminal.
pub fn build_srs(dir: &Path, unsafe_test: bool) -> Result<()> {
    fs::create_dir_all(dir).with_context(|| format!("cannot create `{}`", dir.display()))?;
    let dir = dir.canonicalize()?;
    // The rule a setup applies to the directory it reads.
    crate::safety::check_trusted_dir(&dir).context("not building an SRS in this directory")?;
    let runner = backend()?;
    let extra = Extra {
        srs: None,
        network: !unsafe_test,
    };
    // The directory is the run's work directory in both backends.
    let (mut cmd, _, _) = runner.command_with(&dir, None, &extra)?;
    let action = if unsafe_test {
        eprintln!(
            "WARNING: making the unsafe test SRS. Its secret is public: keys made from it are for \
             tests only."
        );
        "srsUnsafeTest"
    } else {
        "srsIgnition"
    };
    let status = cmd
        .args(["-cmd", action, "-srs", "."])
        .status()
        .context("running gnark")?;
    ensure!(status.success(), "gnark {action} failed ({status})");
    Ok(())
}

/// The verifying key's file, which has to come from outside the proof directory.
fn key_file(public: &Path, trust: &Trust) -> Result<PathBuf> {
    let vk = trust.vk.canonicalize().context("cannot open --plonk-vk")?;
    ensure!(
        !vk.starts_with(public.canonicalize()?),
        "supply --plonk-vk from a trusted source outside the proof directory"
    );
    Ok(vk)
}

/// Hold the key to the published one ([`hold_to_the_published`]), once for a run of `verify`,
/// before the proof is checked under any program id. Returns what the verifier is to be told.
pub fn check_key(public: &Path, trust: &Trust) -> Result<Option<String>> {
    use sha2::{Digest, Sha256};
    let vk = fs::read(key_file(public, trust)?).context("cannot read --plonk-vk")?;
    hold_to_the_published(&hex::encode(Sha256::digest(vk)), trust.accept)
}

/// The verifier supplies both trust anchors; the key has passed [`check_key`]. The statement
/// bytes are checked separately by verify::judge, exactly as for COMPRESS.
pub fn verify(
    public: &Path,
    trust: &Trust,
    proof: &[u8],
    vkey: &str,
    committed: &[u8],
) -> Result<(), Failure> {
    let vk = key_file(public, trust)?;
    let test_keys = trust.accept == Accept::TestKeys;
    verify_with(&backend()?, &vk, test_keys, proof, vkey, committed)
}

fn verify_with(
    runner: &Runner,
    vk: &Path,
    test_keys: bool,
    proof: &[u8],
    vkey: &str,
    committed: &[u8],
) -> Result<(), Failure> {
    let args: &[&str] = if test_keys {
        &["-system", "plonk", "-allow-test-srs"]
    } else {
        &["-system", "plonk"]
    };
    let plonk = VerifyAs {
        name: "PLONK",
        args,
        proof_file: PLONK_PROOF,
    };
    runner
        .verify_as(&plonk, vk, proof, vkey, committed)
        .map_err(name_the_way_out)
}

/// A test key that was refused is the verifier's own key, not a verdict on the proof: the message
/// says how such a key is accepted.
fn name_the_way_out(failure: Failure) -> Failure {
    match failure {
        Failure::Input(e) if e.to_string().contains("unsafe test SRS") => Failure::Input(
            anyhow::anyhow!("{e} (--plonk-test-keys accepts such a key, for tests only)"),
        ),
        other => other,
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use std::os::unix::fs::PermissionsExt;

    use super::*;

    /// For a test of another module: a PLONK wrap with existing test keys in `keys`, run by
    /// the backend at `backend`.
    pub(crate) fn plan_with(backend: PathBuf, keys: PathBuf) -> Plan {
        Plan {
            runner: Runner::Binary(backend),
            keys,
            setup: false,
            srs: None,
            test_keys: true,
        }
    }

    fn shipped_root() -> [u32; 8] {
        pico_verifier::hash::digest_to_u32s(&pico_verifier::shipped_vk_root())
    }

    /// Write a stand-in for pico-gnark, a shell script whose body is `body`, and wait until it
    /// can be run. The tests run in threads of one process: a thread that starts a child while
    /// the script is still open for writing leaves that child holding it open until the child
    /// has started its own program, and the kernel refuses to run a file someone has open for
    /// writing ("Text file busy"). A run with `STAND_IN_READY` set does nothing, and is repeated
    /// until that moment has passed.
    pub(crate) fn stand_in(path: &Path, body: &str) {
        let script = format!("#!/bin/sh\n[ -n \"$STAND_IN_READY\" ] && exit 0\n{body}");
        fs::write(path, script).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
        for _ in 0..500 {
            match std::process::Command::new(path)
                .env("STAND_IN_READY", "1")
                .status()
            {
                Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => {
                    std::thread::sleep(std::time::Duration::from_millis(10))
                }
                other => {
                    assert!(other.unwrap().success());
                    return;
                }
            }
        }
        panic!("`{}` stays busy", path.display());
    }

    /// A stand-in for pico-gnark: a script that prints `stdout` and exits with `code`.
    pub(crate) fn fake_backend(dir: &Path, stdout: &str, code: i32) -> PathBuf {
        let path = dir.join("pico-gnark");
        stand_in(&path, &format!("cat <<'EOF'\n{stdout}\nEOF\nexit {code}\n"));
        path
    }

    fn prepare_err(options: Options, public: &Path) -> String {
        options
            .prepare(public)
            .map(|_| ())
            .map_err(|e| format!("{e:#}"))
            .unwrap_err()
    }

    // The refusals of `prepare` on reuse, reached through `prepare` itself. The backend is looked
    // for after them, so none is needed.
    #[test]
    fn reused_keys_are_checked_before_anything_is_proved() {
        let tmp = tempfile::tempdir().unwrap();
        let out = Layout::new(&tmp.path().join("out"));
        out.create().unwrap();
        let keys = tmp.path().join("keys");
        fs::create_dir(&keys).unwrap();
        let prepare = || {
            prepare_err(
                Options {
                    keys: keys.clone(),
                    setup: false,
                    srs: None,
                },
                &out.public,
            )
        };
        assert!(prepare().contains("missing pk in --keys"), "{}", prepare());
        for name in ["pk", "vk", "ccs"] {
            fs::write(keys.join(name), "x").unwrap();
        }
        assert!(prepare().contains("missing manifest.json"), "{}", prepare());
        let manifest = keys.join("manifest.json");
        let write = |value: serde_json::Value| fs::write(&manifest, value.to_string()).unwrap();

        // Groth16 keys: their manifest names no proof system.
        write(serde_json::json!({"vk_root": shipped_root()}));
        assert!(
            prepare().contains("set up for groth16, not for PLONK"),
            "{}",
            prepare()
        );
        // PLONK keys for another whitelist.
        let mut other = shipped_root();
        other[0] ^= 1;
        write(serde_json::json!({"vk_root": other, "proof_system": "plonk"}));
        assert!(
            prepare().contains("PLONK keys target a different Pico whitelist"),
            "{}",
            prepare()
        );
        // Keys that would do: --srs belongs to a setup.
        write(serde_json::json!({"vk_root": shipped_root(), "proof_system": "plonk"}));
        let err = prepare_err(
            Options {
                keys: keys.clone(),
                setup: false,
                srs: Some(tmp.path().to_owned()),
            },
            &out.public,
        );
        assert!(err.contains("input of a PLONK --setup"), "{err}");
    }

    #[test]
    fn the_manifest_says_which_keys_are_test_keys() {
        let tmp = tempfile::tempdir().unwrap();
        let manifest = tmp.path().join("manifest.json");
        for (text, test_only) in [
            (r#"{"proof_system":"plonk","test_only":true}"#, true),
            (r#"{"proof_system":"plonk","test_only":false}"#, false),
            (r#"{"proof_system":"plonk"}"#, false),
        ] {
            fs::write(&manifest, text).unwrap();
            assert_eq!(manifest_test_only(tmp.path()).unwrap(), test_only, "{text}");
        }
        fs::write(&manifest, "not json").unwrap();
        assert!(manifest_test_only(tmp.path()).is_err());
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
            let err = prepare_err(
                Options {
                    keys: path,
                    setup: true,
                    srs: Some(tmp.path().join("srs")),
                },
                &out.public,
            );
            assert!(err.contains(reason), "{err}");
        }
        assert_eq!(fs::read(keys.join("vk")).unwrap(), b"original");
        assert!(!out.public("keys").exists());
    }

    #[test]
    fn a_setup_takes_an_srs_directory_of_ones_own_from_outside_public() {
        let tmp = tempfile::tempdir().unwrap();
        let out = Layout::new(tmp.path());
        out.create().unwrap();
        let prepare = |srs: Option<PathBuf>| {
            prepare_err(
                Options {
                    keys: tmp.path().join("keys"),
                    setup: true,
                    srs,
                },
                &out.public,
            )
        };
        let srs = tmp.path().join("srs");
        fs::create_dir(&srs).unwrap();
        let info = |kind: &str| {
            let json =
                serde_json::json!({"kind": kind, "canonical_file": "c", "lagrange_file": "l"});
            fs::write(srs.join("srs.json"), json.to_string()).unwrap();
        };

        assert!(prepare(None).contains("needs --srs"));
        // Not an SRS directory; one whose files are missing; one of a kind pico-gnark does not make.
        let err = prepare(Some(srs.clone()));
        assert!(
            err.contains("SRS directory made by `pico-lean plonk-srs`"),
            "{err}"
        );
        info("ignition-sealed");
        let err = prepare(Some(srs.clone()));
        assert!(err.contains("which is not there"), "{err}");
        fs::write(srs.join("c"), "x").unwrap();
        fs::write(srs.join("l"), "x").unwrap();
        info("mine");
        let err = prepare(Some(srs.clone()));
        assert!(err.contains("unknown kind"), "{err}");
        // A file name that leaves the directory is not followed.
        let json = serde_json::json!({"kind": "ignition-sealed", "canonical_file": "../srs/c", "lagrange_file": "l"});
        fs::write(srs.join("srs.json"), json.to_string()).unwrap();
        let err = prepare(Some(srs.clone()));
        assert!(err.contains("which is not there"), "{err}");

        for (kind, unsafe_srs) in [("ignition-sealed", false), ("unsafe-test", true)] {
            info(kind);
            assert_eq!(srs_is_unsafe(&srs).unwrap(), unsafe_srs);
        }

        let inside = out.public("srs");
        fs::create_dir(&inside).unwrap();
        let err = prepare(Some(inside.clone()));
        assert!(err.contains("--srs must be outside public/"), "{err}");
        fs::remove_dir_all(&inside).unwrap();

        // A directory every user can write is not one to make keys from, whatever it says.
        info("ignition-sealed");
        fs::set_permissions(&srs, fs::Permissions::from_mode(0o777)).unwrap();
        let err = prepare(Some(srs.clone()));
        assert!(
            err.contains("--srs") && err.contains("writable by every user"),
            "{err}"
        );
    }

    #[test]
    fn an_srs_is_not_built_where_every_user_can_write() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().join("srs");
        fs::create_dir(&dir).unwrap();
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o777)).unwrap();
        // Refused before a backend is looked for.
        let err = format!("{:#}", build_srs(&dir, true).unwrap_err());
        assert!(err.contains("writable by every user"), "{err}");
        assert!(fs::read_dir(&dir).unwrap().next().is_none());
    }

    #[test]
    fn verifier_refuses_a_vk_from_public_even_through_a_symlink() {
        let tmp = tempfile::tempdir().unwrap();
        let out = Layout::new(tmp.path());
        out.create().unwrap();
        fs::write(out.public("vk"), "untrusted").unwrap();
        let link = tmp.path().join("vk");
        std::os::unix::fs::symlink(out.public("vk"), &link).unwrap();
        let trust = Trust {
            vk: link,
            accept: Accept::TestKeys,
        };
        let err = verify(&out.public, &trust, &[], "", &[]).unwrap_err();
        assert!(
            err.to_string().contains("outside the proof directory"),
            "{err}"
        );
    }

    // Each case runs a stand-in backend for real, through the code that runs pico-gnark.
    #[test]
    fn a_backend_is_held_to_what_the_plonk_wrap_needs() {
        let tmp = tempfile::tempdir().unwrap();
        let check = |stdout: &str, code: i32| {
            let runner = Runner::Binary(fake_backend(tmp.path(), stdout, code));
            require_plonk(&runner).map_err(|e| format!("{e:#}"))
        };
        // What a pico-gnark with the PLONK wrap prints.
        check("capability: plonk\ncapability: plonk-statistical-zk", 0).unwrap();
        // One whose prover lost the option, one from before PLONK, and ones that only resemble
        // the answer: none of them is spent a proof on.
        for (stdout, code) in [
            ("capability: plonk", 0),
            ("failed to koalabear: unknown command: capabilities", 1),
            ("capability: plonk-statistical-zk", 1),
            ("the capability: plonk-statistical-zk is absent", 0),
        ] {
            let err = check(stdout, code).unwrap_err();
            assert!(
                err.contains("cannot make the PLONK wrap") && err.contains("pico-gnark"),
                "{stdout:?}: {err}"
            );
        }
        // A backend that did not run is not called one without PLONK.
        let err = check("", 127).unwrap_err();
        assert!(err.contains("did not run"), "{err}");
        let missing = Runner::Binary(tmp.path().join("no-such-binary"));
        assert!(require_plonk(&missing).is_err());
    }

    /// A stand-in for pico-gnark that records every call beside itself, in `calls`: it answers
    /// the capability question (without the zero-knowledge line once a file `no-zk` is beside
    /// it), "proves" by listing its work directory into `staged` and writing a proof file, makes
    /// the `vk` of a setup, and accepts every proof.
    pub(crate) fn recording_backend(dir: &Path) -> PathBuf {
        let path = dir.join("pico-gnark");
        let script = r#"here=$(dirname "$0")
echo "$*" >> "$here/calls"
prev=
for arg in "$@"; do
    [ "$prev" = "-vk" ] && vk=$arg
    prev=$arg
done
case "$*" in
*"-cmd capabilities"*)
    echo "capability: plonk"
    [ -e "$here/no-zk" ] || echo "capability: plonk-statistical-zk"
    ;;
*"-cmd verify"*) echo "proof verified" ;;
*)
    ls | sort | tr '\n' ' ' > "$here/staged"
    printf 'the proof' > proof.plonk
    [ -e "$vk" ] || printf 'vk' > "$vk"
    ;;
esac
"#;
        stand_in(&path, script);
        path
    }

    // `Plan::run` against a backend that records what it is asked: the capability question again
    // before anything is staged, the proving call with the arguments of its mode, and the check
    // of the proof file. Only the proof's bytes come back; nothing is left in staging.
    #[test]
    fn the_wrap_asks_the_backend_again_and_hands_back_only_the_proof() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().canonicalize().unwrap();
        let backend = recording_backend(&dir);
        let out = Layout::new(&dir.join("out"));
        out.create().unwrap();
        let keys = dir.join("keys");
        fs::create_dir(&keys).unwrap();
        fs::write(keys.join("vk"), "vk").unwrap();
        let vkey = format!("0x{}", "00".repeat(32));
        let stage = |work: &Path| -> Result<()> {
            fs::write(work.join(WRAP_CONSTRAINTS_FILE), "c")?;
            fs::write(work.join(WRAP_WITNESS_FILE), "w")?;
            Ok(())
        };
        let calls = || {
            let text = fs::read_to_string(dir.join("calls")).unwrap();
            fs::remove_file(dir.join("calls")).unwrap();
            text.lines().map(str::to_owned).collect::<Vec<_>>()
        };
        let staging_left = || {
            fs::read_dir(&out.private).unwrap().any(|e| {
                e.unwrap()
                    .file_name()
                    .to_string_lossy()
                    .starts_with(WRAP_STAGING)
            })
        };
        let key_files = |keys: &Path| {
            format!(
                "-pk {0}/pk -vk {0}/vk -ccs {0}/ccs -manifest {0}/manifest.json",
                keys.display()
            )
        };
        let files =
            format!("-constraints {WRAP_CONSTRAINTS_FILE} -witness {WRAP_WITNESS_FILE} -proof {PLONK_PROOF}");

        // Existing keys, made from the test SRS.
        let plan = Plan {
            runner: Runner::Binary(backend.clone()),
            keys: keys.clone(),
            setup: false,
            srs: None,
            test_keys: true,
        };
        let proof = plan.run(&out, &vkey, b"committed", stage).unwrap();
        assert_eq!(proof, b"the proof");
        assert_eq!(
            calls(),
            [
                "-cmd capabilities".to_owned(),
                format!("-system plonk -cmd prove {files} {}", key_files(&keys)),
                format!(
                    "-system plonk -allow-test-srs -cmd verify -vk vk -proof {PLONK_PROOF} -inputs inputs.json"
                ),
            ]
        );
        assert_eq!(
            fs::read_to_string(dir.join("staged")).unwrap(),
            format!("{WRAP_CONSTRAINTS_FILE} {WRAP_WITNESS_FILE} ")
        );
        assert!(!staging_left() && out.private("gnark.log").is_file());
        assert!(fs::read_dir(&out.public).unwrap().next().is_none());

        // A setup: a new key directory of the owner's alone, and the SRS directory.
        let new_keys = dir.join("new-keys");
        let srs = dir.join("srs");
        let plan = Plan {
            runner: Runner::Binary(backend.clone()),
            keys: new_keys.clone(),
            setup: true,
            srs: Some(srs.clone()),
            test_keys: false,
        };
        plan.run(&out, &vkey, b"committed", stage).unwrap();
        assert_eq!(
            calls(),
            [
                "-cmd capabilities".to_owned(),
                format!(
                    "-system plonk -cmd setupAndProve {files} {} -srs {}",
                    key_files(&new_keys),
                    srs.display()
                ),
                format!(
                    "-system plonk -cmd verify -vk vk -proof {PLONK_PROOF} -inputs inputs.json"
                ),
            ]
        );
        let mode = fs::metadata(&new_keys).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o700);

        // The backend was replaced since it was first asked, by one without the option: it is
        // given nothing, and nothing is staged for it.
        fs::write(dir.join("no-zk"), "").unwrap();
        let staged = std::cell::Cell::new(false);
        let plan = Plan {
            runner: Runner::Binary(backend),
            keys,
            setup: false,
            srs: None,
            test_keys: false,
        };
        let err = plan
            .run(&out, &vkey, b"committed", |_| {
                staged.set(true);
                Ok(())
            })
            .unwrap_err();
        assert!(
            format!("{err:#}").contains("cannot make the PLONK wrap"),
            "{err:#}"
        );
        assert!(!staged.get() && !staging_left());
        assert_eq!(calls(), ["-cmd capabilities"]);
    }

    // A setup whose gnark run fails: the key directory it made is removed again if nothing is
    // in it, so that the same command, which asks for a new one, can be run again; a directory
    // gnark wrote into stays.
    #[test]
    fn a_failed_setup_leaves_no_empty_key_directory() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().canonicalize().unwrap();
        let out = Layout::new(&dir.join("out"));
        out.create().unwrap();
        let vkey = format!("0x{}", "00".repeat(32));
        // It answers the capability question, and fails when it is asked to prove: after
        // writing a key file if a file `writes` is beside it.
        let backend = dir.join("pico-gnark");
        let script = r#"here=$(dirname "$0")
prev=
for arg in "$@"; do
    [ "$prev" = "-pk" ] && pk=$arg
    prev=$arg
done
case "$*" in
*"-cmd capabilities"*) echo "capability: plonk"; echo "capability: plonk-statistical-zk" ;;
*) [ -e "$here/writes" ] && printf 'pk' > "$pk"; exit 1 ;;
esac
"#;
        stand_in(&backend, script);
        let setup = |keys: &Path| {
            let plan = Plan {
                runner: Runner::Binary(backend.clone()),
                keys: keys.to_path_buf(),
                setup: true,
                srs: Some(dir.join("srs")),
                test_keys: false,
            };
            let err = plan.run(&out, &vkey, b"committed", |_| Ok(())).unwrap_err();
            assert!(format!("{err:#}").contains("gnark setupAndProve failed"));
        };
        let keys = dir.join("keys");
        setup(&keys);
        assert!(!keys.exists());
        // The same command again is not refused for the directory of the first attempt.
        setup(&keys);
        fs::write(dir.join("writes"), "").unwrap();
        setup(&keys);
        assert_eq!(fs::read(keys.join("pk")).unwrap(), b"pk");
    }

    // The run that is given the witness, as Docker is asked for it: no network, the keys
    // read-only unless they are being made, and the SRS only for a setup, read-only.
    #[test]
    fn the_proving_run_has_no_network_and_the_mounts_of_its_mode() {
        let tmp = tempfile::tempdir().unwrap();
        let args = |setup: bool| {
            let plan = Plan {
                runner: Runner::Docker("local/pico-gnark".into()),
                keys: PathBuf::from("/keys-dir"),
                setup,
                srs: setup.then(|| PathBuf::from("/srs-dir")),
                test_keys: false,
            };
            let (cmd, keys, srs) = plan.proving_command(tmp.path()).unwrap();
            assert_eq!((keys, srs), ("/keys".into(), "/srs".into()));
            cmd.get_args()
                .map(|a| a.to_str().unwrap().to_owned())
                .collect::<Vec<_>>()
        };
        let has = |args: &[String], arg: &str| args.iter().any(|a| a == arg);
        let setup = args(true);
        assert!(has(&setup, "--network=none"), "{setup:?}");
        assert!(has(&setup, "/keys-dir:/keys:rw") && has(&setup, "/srs-dir:/srs:ro"));
        let reuse = args(false);
        assert!(has(&reuse, "--network=none"), "{reuse:?}");
        assert!(has(&reuse, "/keys-dir:/keys:ro"));
        assert!(!reuse.iter().any(|a| a.ends_with(":/srs:ro")), "{reuse:?}");
        assert_eq!(reuse.iter().filter(|a| *a == "--volume").count(), 2);
    }

    #[test]
    fn a_key_is_the_published_one_or_is_acknowledged() {
        let other = "00".repeat(32);
        // The published key: no word about it, whatever is accepted besides.
        for accept in [Accept::Published, Accept::TestKeys, Accept::Unpublished] {
            assert_eq!(
                hold_to_the_published(PUBLISHED_VK_SHA256, accept).unwrap(),
                None
            );
        }
        // Any other key is refused, with both hashes and both ways out.
        let refused = hold_to_the_published(&other, Accept::Published).unwrap_err();
        let refused = Failure::from(refused);
        assert_eq!(refused.exit_code(), 1);
        for said in [
            other.as_str(),
            PUBLISHED_VK_SHA256,
            "--plonk-test-keys",
            "--plonk-unpublished-key",
        ] {
            assert!(refused.to_string().contains(said), "{refused}");
        }
        // A test key is taken as such, and the command says so before it runs.
        assert_eq!(
            hold_to_the_published(&other, Accept::TestKeys).unwrap(),
            None
        );
        let said = hold_to_the_published(&other, Accept::Unpublished)
            .unwrap()
            .unwrap();
        assert!(
            said.contains(&other) && said.contains("rests on whoever vouches"),
            "{said}"
        );
    }

    #[test]
    fn the_key_file_itself_is_held_to_the_published_one() {
        let dir = tempfile::tempdir().unwrap();
        let public = dir.path().join("public");
        fs::create_dir(&public).unwrap();
        let vk = dir.path().join("vk");
        fs::write(&vk, b"a key of another circuit").unwrap();
        let trust = |accept| Trust {
            vk: vk.clone(),
            accept,
        };
        let refused = check_key(&public, &trust(Accept::Published)).unwrap_err();
        assert!(
            refused
                .to_string()
                .contains("not the verifying key published"),
            "{refused}"
        );
        assert!(check_key(&public, &trust(Accept::Unpublished))
            .unwrap()
            .is_some());
        // A key from the proof directory is not looked at.
        let inside = Trust {
            vk: public.join("vk"),
            accept: Accept::Unpublished,
        };
        fs::write(&inside.vk, b"a key").unwrap();
        let refused = check_key(&public, &inside).unwrap_err();
        assert!(
            refused.to_string().contains("outside the proof directory"),
            "{refused}"
        );
    }

    #[test]
    fn the_published_key_is_for_the_pinned_whitelist() {
        assert_eq!(
            shipped_root(),
            PUBLISHED_FOR_VK_ROOT,
            "the pinned Pico has another whitelist than the published PLONK key: make the key \
             again from the Ignition SRS (`prove --plonk --setup`), publish the SHA-256 of its \
             files in docs/wraps.md, and set the two constants to it"
        );
    }

    #[test]
    fn the_document_publishes_the_key_the_verifier_is_held_to() {
        let vk: Vec<&str> = include_str!("../../docs/wraps.md")
            .lines()
            .filter_map(|line| line.strip_prefix("vk "))
            .map(str::trim)
            .collect();
        assert_eq!(vk, [PUBLISHED_VK_SHA256]);
    }

    #[test]
    fn a_refused_test_key_names_the_way_out_and_stays_exit_1() {
        let refused = Failure::Input(anyhow::anyhow!(
            "gnark verify could not run: the verifying key was made from the unsafe test SRS, \
             for which anyone can forge proofs: refused unless test keys are explicitly accepted"
        ));
        let named = name_the_way_out(refused);
        assert_eq!(named.exit_code(), 1);
        assert!(named.to_string().contains("--plonk-test-keys"), "{named}");
        // Nothing else is touched: another key error, and a rejected proof.
        let other = name_the_way_out(Failure::Input(anyhow::anyhow!(
            "gnark verify could not run: failed to read the verifying key: vk is not a PLONK key"
        )));
        assert!(!other.to_string().contains("--plonk-test-keys"), "{other}");
        let rejected = name_the_way_out(Failure::ProofRejected("unsafe test SRS".into()));
        assert_eq!(rejected.exit_code(), 4);
        assert!(!rejected.to_string().contains("--plonk-test-keys"));
    }
}
