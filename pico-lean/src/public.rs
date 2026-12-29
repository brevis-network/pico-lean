//! Everything a verifier derives from public material alone: the public environment (Lean core and
//! the project's lake dependencies, cached) and the expected `PublicStatement` for a challenge.

use std::path::{Path, PathBuf};

use anyhow::{ensure, Context, Result};
use sha2::{Digest, Sha256};

use crate::{
    advice::Kind,
    checker::Checker,
    lean::{self, Toolchain},
    stmt::{self, PublicStatement},
};

/// Bumped whenever the cached file's meaning changes.
const CACHE_SCHEMA: &str = "pico-lean-public-env-v4";
pub use stmt::pubenv::cache::PublicEnv;

#[cfg(any(test, feature = "test-faults"))]
pub fn decode32(h: &str) -> Result<[u8; 32]> {
    let h = strip_0x(h);
    let v = hex::decode(h).with_context(|| format!("`{h}` is not hex"))?;
    v.try_into()
        .map_err(|v: Vec<u8>| anyhow::anyhow!("expected 32 bytes, got {}", v.len()))
}

/// `h` without a `0x` or `0X` prefix.
pub fn strip_0x(h: &str) -> &str {
    h.strip_prefix("0x")
        .or_else(|| h.strip_prefix("0X"))
        .unwrap_or(h)
}

fn cache_path() -> Result<PathBuf> {
    if let Some(d) = std::env::var_os("PICO_LEAN_CACHE") {
        return Ok(PathBuf::from(d));
    }
    if let Some(d) = std::env::var_os("XDG_CACHE_HOME") {
        return Ok(PathBuf::from(d).join("pico-lean"));
    }
    let home = std::env::var_os("HOME").context("HOME is not set; set PICO_LEAN_CACHE")?;
    Ok(PathBuf::from(home).join(".cache/pico-lean"))
}

/// The cache dir, created owner-only if missing. Its environment roots and pico-gnark build are
/// trusted, so a directory another user can write to is refused.
pub fn cache_dir() -> Result<PathBuf> {
    use std::os::unix::fs::DirBuilderExt;
    let dir = cache_path()?;
    std::fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&dir)
        .with_context(|| format!("cannot create `{}`", dir.display()))?;
    crate::safety::check_trusted_dir(&dir)
        .context("not using this cache dir; set PICO_LEAN_CACHE to a directory you own")?;
    Ok(dir)
}

/// Where the verifier side keeps the log of building the Challenge (public sources only), so the
/// path an error names still exists afterwards. One per run, since runs share the cache dir.
fn challenge_log() -> Result<PathBuf> {
    Ok(cache_dir()?.join(format!("lake-challenge-{}.log", std::process::id())))
}

/// Identifies the leaf encoding this binary computes: the hash of the running executable, so a
/// rebuilt `pico-lean` (possibly with another statement crate) never reads an older cache.
fn binary_id() -> Result<String> {
    let exe = std::fs::read(std::env::current_exe()?)?;
    Ok(hex::encode(Sha256::digest(&exe)))
}

/// Cache key: binary, toolchain, the compiled files the export reads (see [`files_digest`]),
/// module list and the statement format.
fn cache_key(binary: &str, toolchain_version: &str, files: &str, modules: &[String]) -> String {
    let mut h = Sha256::new();
    for part in [
        CACHE_SCHEMA,
        binary,
        lean::LEAN_TOOLCHAIN,
        toolchain_version,
        files,
    ] {
        h.update((part.len() as u64).to_le_bytes());
        h.update(part.as_bytes());
    }
    h.update(stmt::FORMAT_VERSION.to_le_bytes());
    for m in modules {
        h.update((m.len() as u64).to_le_bytes());
        h.update(m.as_bytes());
    }
    hex::encode(&h.finalize()[..16])
}

/// Digest of the compiled files the export of the public environment reads besides the
/// toolchain's own library: those `named` lists, without the Challenge's own module where
/// no `--public-module` is it or imports it ([`lean::Named::files_besides_the_file`]). Of
/// each file the module it is a part of, the suffix it is read by, and the SHA-256 of its
/// content. Where a file is on disk does not enter. Two exports with the same digest read
/// the same bytes under the same names, so a file that has changed is never given an
/// environment that was exported from what it was before; and an edit of the Challenge,
/// which the environment is not exported from, leaves the digest as it is.
///
/// The content is hashed, and no hash that Lake keeps of it is trusted: Lake's own are 64
/// bits wide and not cryptographic.
fn files_digest(named: &lean::Named) -> Result<String> {
    use rayon::prelude::*;
    let files: Vec<_> = named.files_besides_the_file().collect();
    let contents: Vec<Result<[u8; 32]>> = files
        .par_iter()
        .map(|(_, _, file)| file_digest(file))
        .collect();
    let mut h = Sha256::new();
    for ((module, suffix, _), content) in files.iter().zip(contents) {
        for part in [module.as_bytes(), suffix.as_bytes()] {
            h.update((part.len() as u64).to_le_bytes());
            h.update(part);
        }
        h.update(content?);
    }
    Ok(hex::encode(h.finalize()))
}

/// SHA-256 of the content of `file`.
fn file_digest(file: &Path) -> Result<[u8; 32]> {
    use std::io::Read;
    let read = || -> std::io::Result<[u8; 32]> {
        let mut source = std::fs::File::open(file)?;
        let mut h = Sha256::new();
        let mut buffer = vec![0u8; 1 << 20];
        loop {
            match source.read(&mut buffer)? {
                0 => return Ok(h.finalize().into()),
                n => h.update(&buffer[..n]),
            }
        }
    };
    read().with_context(|| format!("cannot read `{}`", file.display()))
}

/// Which modules are public, and whether to bypass the cache. Prover and verifier must pass the
/// same `--public-module`s; the committed root makes any difference visible.
#[derive(clap::Args, Debug, Clone, Default)]
pub struct EnvArgs {
    /// Re-export the public environment instead of using the cache.
    #[arg(long)]
    pub refresh_env: bool,
    /// An extra public module besides the Challenge's imports (repeatable; prover and verifier
    /// must pass the same ones).
    #[arg(long = "public-module", value_name = "MODULE")]
    pub public_modules: Vec<String>,
    /// Compile this package of the Lake workspace from its sources in this run (repeatable):
    /// for a package whose compiled files you do not take on trust. Its build directory is
    /// removed first, Lake fetches no prebuilt files by itself in the run, and the run
    /// unpacks no prebuilt archive: where the build needs one, the run is refused.
    #[arg(long = "from-source", value_name = "PACKAGE")]
    pub from_source: Vec<String>,
}

/// What [`build_public`] built.
pub(crate) struct BuiltPublic {
    /// The Challenge's module, which is exported by name.
    pub module: String,
    /// The compiled files Lake names for the Challenge's module, for the `--public-module`s
    /// and for every module they import: all that the public exports read, the toolchain's
    /// own library aside.
    pub named: lean::Named,
}

/// `lake build` of the Challenge's file and of the extra `--public-module`s, with Lake's output
/// in `log`. Lake built the Challenge's module from the file `challenge`, or this fails. A
/// `--public-module` is a module name, and may be a dependency's.
pub(crate) fn build_public(
    project: &Path,
    tc: &Toolchain,
    challenge: &Path,
    args: &EnvArgs,
    log: &Path,
) -> Result<BuiltPublic> {
    let challenge = lean::ProjectFile::new(project, challenge)?;
    // Toolchain modules are prebuilt and are not lake targets; they stay in `modules` below.
    let mut extra = Vec::new();
    for m in &args.public_modules {
        if !tc.ships_module(m) && *m != challenge.module && !extra.contains(m) {
            extra.push(m.clone());
        }
    }
    let mut named = tc.build(project, &challenge, &extra, log, true)?;
    // The Challenge's own module as a `--public-module`: the environment is exported from it.
    if args.public_modules.contains(&challenge.module) {
        named.the_file_is_read();
    }
    Ok(BuiltPublic {
        module: challenge.module,
        named,
    })
}

/// The public environment: everything the Challenge imports (transitively), plus the extra
/// `--public-module`s. One consistent environment, since the Challenge itself compiles.
pub fn public_env(
    project: &Path,
    tc: &Toolchain,
    challenge: &Path,
    args: &EnvArgs,
) -> Result<PublicEnv> {
    let dir = cache_dir()?;
    // One log per run: concurrent runs share the cache dir.
    let log = dir.join(format!("lake-public-{}.log", std::process::id()));
    let built = build_public(project, tc, challenge, args, &log)?;
    std::fs::remove_file(&log).ok();
    let modules = lean::ModuleDir::in_dir(&dir, &built.named)?;
    public_env_after_build(project, tc, challenge, args, &built.named, &modules)
}

/// Load or export [`PublicEnv`] once [`build_public`] has built what it is made of: `named`,
/// which the export reads through `module_dir`.
pub(crate) fn public_env_after_build(
    project: &Path,
    tc: &Toolchain,
    challenge: &Path,
    args: &EnvArgs,
    named: &lean::Named,
    module_dir: &lean::ModuleDir,
) -> Result<PublicEnv> {
    let refresh = args.refresh_env;
    let dir = cache_dir()?;
    let mut modules = tc.direct_imports(project, module_dir, challenge)?;
    modules.extend(args.public_modules.iter().cloned());
    modules.sort();
    modules.dedup();
    let files = files_digest(named)?;
    let key = cache_key(&binary_id()?, &tc.version, &files, &modules);
    let cached = dir.join(format!("env-{key}.bin"));
    if cached.is_file() && !refresh {
        let bytes = std::fs::read(&cached)?;
        return PublicEnv::decode_bin(&bytes).with_context(|| {
            format!(
                "corrupt cache `{}`; rerun with --refresh-env",
                cached.display()
            )
        });
    }

    // The modules named at the root, as `env-root` counts them: their closure, which is the
    // environment, has its size in the line that follows the export ([`size_of`]).
    eprintln!(
        "exporting the public environment ({} root module(s)); cached afterwards in {}",
        modules.len(),
        dir.display()
    );
    // Temporary files are per process and the cache file appears by an atomic rename, so concurrent
    // runs with a cold cache never see each other's partial files. Two runs that both export write
    // the same content for the same key, so the later rename is harmless.
    let export_file = tempfile::Builder::new()
        .prefix(&format!("env-{key}."))
        .suffix(".ndjson.tmp")
        .tempfile_in(&dir)?;
    let export_path = export_file.path().to_path_buf();
    let result = (|| {
        tc.export(project, module_dir, &modules, &[], &export_path)?;
        let export = std::fs::read(&export_path)?;
        // Unlink the multi-GiB NDJSON temp file before building the tree and drop `export` inside
        // `build_public_env_owned` before `ExportFile` and `Analysis` are constructed.
        let _ = std::fs::remove_file(&export_path);
        let export_format = stmt::export_format_version(&export)?;
        // Unsafe/partial records are dropped, every unit's axiom closure is computed with proofs,
        // and the kernel-special names must all be clean leaves.
        let built = stmt::pubenv::build_public_env_owned(export, None, true)
            .map_err(|e| anyhow::anyhow!("public environment: {e}"))?;
        Ok::<_, anyhow::Error>(PublicEnv {
            root: built.tree.root(),
            export_format,
            axiom_whitelist: built.whitelist,
            leaves: built.tree.leaves().to_vec(),
            modules: modules.clone(),
        })
    })();
    drop(export_file);
    let env = result?;
    // The key is of the files as they were before the export: what was read is what it names.
    ensure!(
        files_digest(named)? == files,
        "a compiled module changed while the public environment was exported from it: run the \
         command again"
    );
    let mut tmp = tempfile::Builder::new()
        .prefix(&format!("env-{key}."))
        .suffix(".bin.tmp")
        .tempfile_in(&dir)?;
    std::io::Write::write_all(&mut tmp, &env.encode_bin())?;
    tmp.persist(&cached)
        .with_context(|| format!("cannot write `{}`", cached.display()))?;
    Ok(env)
}

/// The size of a public environment, as a message gives it: the modules named at its root (the
/// Challenge's imports and every `--public-module`), and the leaves of their whole closure. A
/// proof takes every leaf as true, so the second number is the size of what is trusted.
pub fn size_of(env: &PublicEnv) -> String {
    format!(
        "{} root module(s), {} leaves",
        env.modules.len(),
        env.leaf_count()
    )
}

/// Export `target` from an already-built `challenge_module` into `out`, reading the modules
/// of `module_dir`.
pub(crate) fn export_challenge_after_build(
    project: &Path,
    tc: &Toolchain,
    module_dir: &lean::ModuleDir,
    challenge_module: &str,
    target: &str,
    out: &Path,
) -> Result<Vec<u8>> {
    tc.export(
        project,
        module_dir,
        &[challenge_module.to_string()],
        &[target.to_string()],
        out,
    )?;
    Ok(std::fs::read(out)?)
}

/// A fresh private scratch directory (unpredictable name, owner-only on Unix), removed on drop.
pub fn scratch_dir() -> Result<tempfile::TempDir> {
    let mut builder = tempfile::Builder::new();
    builder.prefix("pico-lean-");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        builder.permissions(std::fs::Permissions::from_mode(0o700));
    }
    Ok(builder.tempdir()?)
}

/// What a verifier expects for `target`: its own Challenge export and the statement it implies.
pub struct Expectation {
    pub challenge_export: Vec<u8>,
    pub statement: PublicStatement,
}

/// The verifier-side sequence shared by `statement` and `verify`: build and export the Challenge,
/// load the public environment, and compute the expected statement.
pub fn expectation(
    challenge: &Path,
    project: Option<&Path>,
    target: &str,
    env_args: &EnvArgs,
    checker: Checker,
) -> Result<Expectation> {
    let project = lean::find_project(challenge, project)?;
    let mut tc = Toolchain::locate(&project)?;
    tc.compile_from_source(&project, &env_args.from_source)?;
    let scratch = scratch_dir()?;
    let log = challenge_log()?;
    let built = build_public(&project, &tc, challenge, env_args, &log)?;
    // Kept only when the build failed, for the path the error names.
    std::fs::remove_file(&log).ok();
    // Both exports read the modules Lake named, and no directory of the workspace.
    let modules = lean::ModuleDir::in_dir(&cache_dir()?, &built.named)?;
    let challenge_out = scratch.path().join("challenge.ndjson");
    let (challenge_res, env_res) = std::thread::scope(|scope| {
        let export_job = scope.spawn(|| {
            export_challenge_after_build(
                &project,
                &tc,
                &modules,
                &built.module,
                target,
                &challenge_out,
            )
        });
        let env_job = scope.spawn(|| {
            public_env_after_build(&project, &tc, challenge, env_args, &built.named, &modules)
        });
        (export_job.join().unwrap(), env_job.join().unwrap())
    });
    let challenge_export = challenge_res?;
    let env = env_res?;
    eprintln!("public environment: {}", size_of(&env));
    let statement = checker.stamp(expected_statement(&challenge_export, target, &env)?);
    Ok(Expectation {
        challenge_export,
        statement,
    })
}

/// Units of `export` that use a public name but are not exactly the published unit: some member
/// names missing from `leaves` (sorted by key), or a different unit digest. Returns their first
/// member names.
fn mismatched_public_units(leaves: &[stmt::EnvLeaf], export: &[u8]) -> Result<Vec<String>> {
    let ef = stmt::parse_export(export)?;
    let a = stmt::canon::Analysis::new(&ef)?;
    let get = |key: &[u8]| {
        leaves
            .binary_search_by(|l| l.key.as_slice().cmp(key))
            .ok()
            .map(|i| &leaves[i])
    };
    let mut bad = Vec::new();
    for &(s, e, digest) in &a.units {
        let hits: Vec<_> = (s..e).filter_map(|i| get(&a.keys[i])).collect();
        if !hits.is_empty() && (hits.len() != e - s || hits.iter().any(|l| l.digest != digest)) {
            bad.push(a.names[s].clone());
        }
    }
    Ok(bad)
}

/// What the guest must commit for `target`, computed from the verifier's own challenge export and
/// public environment. Every challenge constant that is public must match its public leaf.
pub fn expected_statement(
    challenge_export: &[u8],
    target: &str,
    env: &PublicEnv,
) -> Result<PublicStatement> {
    let leaves = env.verified_leaves()?;
    expected_statement_with_leaves(challenge_export, target, env, &leaves)
}

/// [`expected_statement`] when `leaves` have already been verified against `env.root` (e.g. via
/// `env.tree()`).
pub(crate) fn expected_statement_with_leaves(
    challenge_export: &[u8],
    target: &str,
    env: &PublicEnv,
    leaves: &[stmt::EnvLeaf],
) -> Result<PublicStatement> {
    let format = stmt::export_format_version(challenge_export)?;
    ensure!(
        format == env.export_format,
        "the challenge export is format {format}, the public environment {}",
        env.export_format
    );
    // A challenge unit that uses a public name must be exactly the published unit. Only
    // digests are compared: the challenge's own `sorry` legitimately reaches unclean public units.
    let bad = mismatched_public_units(leaves, challenge_export)?;
    ensure!(
        bad.is_empty(),
        "the challenge differs from the public environment for {} unit(s) (first: `{}`); was it \
         built against another toolchain or dependency revision?",
        bad.len(),
        bad.first().map(String::as_str).unwrap_or_default()
    );
    PublicStatement::expected(challenge_export, target, env.root, &env.axiom_whitelist).map_err(
        |e| {
            // The Challenge's export has no declaration of the name asked for.
            let missing = format!("declaration {target} not found");
            let kind = match &e {
                stmt::Error::Policy(why) if *why == missing => Kind::TheoremNotInChallenge,
                _ => Kind::Other,
            };
            kind.of(anyhow::anyhow!("challenge: {e}"))
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stmt::{AxiomSpec, EnvLeaf, PublicEnvTree};

    #[test]
    fn cache_key_moves_with_every_input() {
        let m = vec!["Init".to_string(), "Mathlib".to_string()];
        let base = cache_key("b", "Lean 4.36.0", "f", &m);
        assert_eq!(base, cache_key("b", "Lean 4.36.0", "f", &m));
        assert_ne!(base, cache_key("c", "Lean 4.36.0", "f", &m));
        assert_ne!(base, cache_key("b", "Lean 4.36.1", "f", &m));
        assert_ne!(base, cache_key("b", "Lean 4.36.0", "f2", &m));
        assert_ne!(base, cache_key("b", "Lean 4.36.0", "f", &m[..1]));
        // Length-prefixed: moving a boundary changes the key.
        assert_ne!(cache_key("b", "a", "bc", &m), cache_key("b", "ab", "c", &m));
    }

    /// A [`lean::Named`] as Lake's answers give it: `modules` with one file each, or with
    /// the three parts of a module of the module system.
    fn named(modules: &[(&str, &[&Path])]) -> lean::Named {
        let setup = serde_json::json!({
            "name": "_unknown", "isModule": false,
            "importArts": modules
                .iter()
                .map(|(module, files)| (module.to_string(), serde_json::json!([files])))
                .collect::<serde_json::Map<_, _>>(),
        });
        lean::Named::of_setup(&setup.to_string()).unwrap()
    }

    #[test]
    fn files_digest_is_of_the_names_and_the_content() {
        let dir = tempfile::tempdir().unwrap();
        let (a, b) = (dir.path().join("a"), dir.path().join("b"));
        for lib in [&a, &b] {
            std::fs::create_dir_all(lib).unwrap();
            std::fs::write(lib.join("Defs.olean"), "defs").unwrap();
            std::fs::write(lib.join("Mod.olean"), "mod").unwrap();
            std::fs::write(lib.join("Mod.olean.server"), "server").unwrap();
            std::fs::write(lib.join("Mod.olean.private"), "private").unwrap();
        }
        let of = |lib: &Path| {
            named(&[
                ("Lib.Defs", &[&lib.join("Defs.olean")]),
                (
                    "Lib.Mod",
                    &[
                        &lib.join("Mod.olean"),
                        &lib.join("Mod.olean.server"),
                        &lib.join("Mod.olean.private"),
                    ],
                ),
            ])
        };
        let base = files_digest(&of(&a)).unwrap();
        assert_eq!(base, files_digest(&of(&a)).unwrap());
        // The same files in another place.
        assert_eq!(base, files_digest(&of(&b)).unwrap());
        // A file under another module's name, and a module less.
        let renamed = named(&[
            ("Lib.Other", &[&a.join("Defs.olean")]),
            (
                "Lib.Mod",
                &[
                    &a.join("Mod.olean"),
                    &a.join("Mod.olean.server"),
                    &a.join("Mod.olean.private"),
                ],
            ),
        ]);
        assert_ne!(base, files_digest(&renamed).unwrap());
        let fewer = named(&[("Lib.Defs", &[&a.join("Defs.olean")])]);
        assert_ne!(base, files_digest(&fewer).unwrap());
        // Every part of a module counts, and two parts are not one with both contents.
        for (file, content) in [
            ("Defs.olean", "defs2"),
            ("Mod.olean.private", "private2"),
            ("Mod.olean.server", "serverprivate"),
        ] {
            let kept = std::fs::read(a.join(file)).unwrap();
            std::fs::write(a.join(file), content).unwrap();
            assert_ne!(base, files_digest(&of(&a)).unwrap(), "{file}");
            std::fs::write(a.join(file), kept).unwrap();
        }
        assert_eq!(base, files_digest(&of(&a)).unwrap());
        // A file that cannot be read is an error, and never an absent part.
        std::fs::remove_file(a.join("Mod.olean.server")).unwrap();
        let e = files_digest(&of(&a)).unwrap_err();
        assert!(format!("{e:#}").starts_with("cannot read `"), "{e:#}");
    }

    #[test]
    fn a_files_content_is_hashed_whole() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("Big.olean");
        // Longer than one read of the hasher's buffer.
        let content: Vec<u8> = (0..(3 << 20) + 17).map(|i| (i % 251) as u8).collect();
        std::fs::write(&file, &content).unwrap();
        let whole: [u8; 32] = Sha256::digest(&content).into();
        assert_eq!(file_digest(&file).unwrap(), whole);
        std::fs::write(&file, "").unwrap();
        let empty: [u8; 32] = Sha256::digest(b"").into();
        assert_eq!(file_digest(&file).unwrap(), empty);
    }

    #[test]
    fn hex32_roundtrip() {
        let b = [7u8; 32];
        assert_eq!(decode32(&stmt::hex32(&b)).unwrap(), b);
        assert_eq!(decode32(&stmt::hex32(&b).replace("0x", "0X")).unwrap(), b);
        assert!(decode32("0x1234").is_err());
        assert!(decode32("zz").is_err());
    }

    #[test]
    fn public_env_binary_cache_roundtrip_and_rejects_corruption() {
        let leaves = vec![
            EnvLeaf {
                name: "Init.Nat".into(),
                key: stmt::name_key_of_str("Init.Nat"),
                digest: [1u8; 32],
                axioms_ok: true,
            },
            EnvLeaf {
                name: "Init.Sorry".into(),
                key: stmt::name_key_of_str("Init.Sorry"),
                digest: [2u8; 32],
                axioms_ok: false,
            },
        ];
        let tree = PublicEnvTree::new(leaves.clone()).unwrap();
        let env = PublicEnv {
            root: tree.root(),
            export_format: "3.1.0".into(),
            axiom_whitelist: vec![AxiomSpec {
                name: "propext".into(),
                digest: [9u8; 32],
            }],
            leaves: tree.leaves().to_vec(),
            modules: vec!["Init".into()],
        };
        let encoded = env.encode_bin();
        let decoded = PublicEnv::decode_bin(&encoded).unwrap();
        assert_eq!(decoded.root, env.root);
        assert_eq!(decoded.export_format, env.export_format);
        assert_eq!(decoded.axiom_whitelist, env.axiom_whitelist);
        assert_eq!(decoded.modules, env.modules);
        assert_eq!(decoded.leaf_count(), 2);
        assert_eq!(decoded.tree().unwrap().root(), env.root);

        let mut bad_magic = encoded.clone();
        bad_magic[0] ^= 1;
        assert!(PublicEnv::decode_bin(&bad_magic).is_err());

        let mut trailing = encoded.clone();
        trailing.push(0);
        assert!(PublicEnv::decode_bin(&trailing).is_err());

        assert!(PublicEnv::decode_bin(&encoded[..encoded.len() - 1]).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn scratch_dir_is_owner_only() {
        use std::os::unix::fs::PermissionsExt;
        let dir = scratch_dir().unwrap();
        let mode = std::fs::metadata(dir.path()).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o700);
    }
}
