//! Everything a verifier derives from public material alone: the public environment (Lean core and
//! the project's lake dependencies, cached) and the expected `PublicStatement` for a challenge.

use std::path::{Path, PathBuf};

use anyhow::{ensure, Context, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::{
    lean::{self, Toolchain},
    stmt::{self, AxiomSpec, EnvLeaf, PublicEnvTree, PublicStatement},
};

/// Bumped whenever the cached file's meaning changes.
const CACHE_SCHEMA: &str = "pico-lean-public-env-v2";

/// The public environment, reduced to what proving and verifying need.
#[derive(Serialize, Deserialize)]
pub struct PublicEnv {
    pub root: [u8; 32],
    pub export_format: String,
    pub axiom_whitelist: Vec<AxiomSpec>,
    /// `(name, key hex, unit digest hex, axioms_ok)`, sorted by key.
    leaves: Vec<(String, String, String, bool)>,
    pub modules: Vec<String>,
    /// What building the tree dropped or flagged, for the record.
    pub unsafe_records_dropped: usize,
    pub unclean_units: usize,
}

impl PublicEnv {
    pub fn leaf_count(&self) -> usize {
        self.leaves.len()
    }

    pub fn leaves(&self) -> Result<Vec<EnvLeaf>> {
        self.leaves
            .iter()
            .map(|(name, key, digest, axioms_ok)| {
                Ok(EnvLeaf {
                    name: name.clone(),
                    key: hex::decode(key)?,
                    digest: decode32(digest)?,
                    axioms_ok: *axioms_ok,
                })
            })
            .collect()
    }

    pub fn tree(&self) -> Result<PublicEnvTree> {
        let tree = PublicEnvTree::new(self.leaves()?).map_err(anyhow::Error::msg)?;
        ensure!(
            tree.root() == self.root,
            "cached public environment is corrupt (root mismatch); rerun with --refresh-env"
        );
        Ok(tree)
    }
}

pub fn decode32(h: &str) -> Result<[u8; 32]> {
    let h = h.strip_prefix("0x").unwrap_or(h);
    let v = hex::decode(h).with_context(|| format!("`{h}` is not hex"))?;
    v.try_into()
        .map_err(|v: Vec<u8>| anyhow::anyhow!("expected 32 bytes, got {}", v.len()))
}

fn cache_dir() -> Result<PathBuf> {
    if let Some(d) = std::env::var_os("PICO_LEAN_CACHE") {
        return Ok(PathBuf::from(d));
    }
    if let Some(d) = std::env::var_os("XDG_CACHE_HOME") {
        return Ok(PathBuf::from(d).join("pico-lean"));
    }
    let home = std::env::var_os("HOME").context("HOME is not set; set PICO_LEAN_CACHE")?;
    Ok(PathBuf::from(home).join(".cache/pico-lean"))
}

/// Identifies the leaf encoding this binary computes: the hash of the running executable, so a
/// rebuilt `pico-lean` (possibly with another statement crate) never reads an older cache.
fn binary_id() -> Result<String> {
    let exe = std::fs::read(std::env::current_exe()?)?;
    Ok(hex::encode(Sha256::digest(&exe)))
}

/// Cache key: binary, toolchain, lake manifest, the project's own public modules (see
/// [`local_modules_digest`]), module list and the statement format.
pub fn cache_key(
    binary: &str,
    toolchain_version: &str,
    manifest: &str,
    local_modules: &str,
    modules: &[String],
) -> String {
    let mut h = Sha256::new();
    for part in [
        CACHE_SCHEMA,
        binary,
        lean::LEAN_TOOLCHAIN,
        toolchain_version,
        manifest,
        local_modules,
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

/// Digest of the built `.olean` files of every module in `modules` that lives in the project's own
/// build dir `lib`, and of the local modules they import (found through their sources under
/// `src`). Unlike package and toolchain modules, these are pinned by neither the manifest nor the
/// toolchain version, so editing one must change the cache key.
fn local_modules_digest(
    lib: &Path,
    src: &Path,
    modules: &[String],
    imports: impl Fn(&Path) -> Result<Vec<String>>,
) -> Result<String> {
    let mut seen = std::collections::BTreeMap::new();
    let mut todo = modules.to_vec();
    while let Some(m) = todo.pop() {
        if seen.contains_key(&m) {
            continue;
        }
        let Some(rel) = lean::module_rel_path(&m) else {
            continue;
        };
        let olean = with_ext(&lib.join(&rel), "olean");
        if !olean.is_file() {
            continue;
        }
        let mut h = Sha256::new();
        for ext in ["olean", "olean.private", "olean.server"] {
            let f = with_ext(&lib.join(&rel), ext);
            if f.is_file() {
                let bytes =
                    std::fs::read(&f).with_context(|| format!("cannot read `{}`", f.display()))?;
                h.update(ext.as_bytes());
                h.update((bytes.len() as u64).to_le_bytes());
                h.update(&bytes);
            }
        }
        seen.insert(m, hex::encode(h.finalize()));
        let source = with_ext(&src.join(&rel), "lean");
        if source.is_file() {
            todo.extend(imports(&source)?);
        }
    }
    let mut h = Sha256::new();
    for (m, d) in &seen {
        h.update((m.len() as u64).to_le_bytes());
        h.update(m.as_bytes());
        h.update(d.as_bytes());
    }
    Ok(hex::encode(h.finalize()))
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
}

/// The public environment: everything the Challenge imports (transitively), plus the extra
/// `--public-module`s. One consistent environment, since the Challenge itself compiles.
pub fn public_env(
    project: &Path,
    tc: &Toolchain,
    challenge: &Path,
    args: &EnvArgs,
) -> Result<PublicEnv> {
    let refresh = args.refresh_env;
    let dir = cache_dir()?;
    std::fs::create_dir_all(&dir).with_context(|| format!("cannot create `{}`", dir.display()))?;
    let mut targets = vec![lean::module_name(project, challenge)?];
    // Toolchain modules are prebuilt and are not lake targets; they stay in `modules` below.
    targets.extend(
        args.public_modules
            .iter()
            .filter(|m| !tc.ships_module(m))
            .cloned(),
    );
    tc.lake_build(project, &targets, &dir.join("lake-public.log"), true)?;
    let mut modules = tc.direct_imports(project, challenge)?;
    modules.extend(args.public_modules.iter().cloned());
    modules.sort();
    modules.dedup();
    let manifest_path = project.join("lake-manifest.json");
    let manifest = match std::fs::read_to_string(&manifest_path) {
        Ok(text) => format!("manifest:{text}"),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => "no-manifest".to_string(),
        Err(e) => return Err(e).context(format!("cannot read `{}`", manifest_path.display())),
    };
    let local = local_modules_digest(
        &project.join(".lake/build/lib/lean"),
        project,
        &modules,
        |src| tc.direct_imports(project, src),
    )?;
    let key = cache_key(&binary_id()?, &tc.version, &manifest, &local, &modules);
    let cached = dir.join(format!("env-{key}.json"));
    if cached.is_file() && !refresh {
        let text = std::fs::read(&cached)?;
        return serde_json::from_slice(&text).with_context(|| {
            format!(
                "corrupt cache `{}`; rerun with --refresh-env",
                cached.display()
            )
        });
    }

    eprintln!(
        "exporting the public environment ({} module(s)); cached afterwards in {}",
        modules.len(),
        dir.display()
    );
    let export_path = dir.join(format!("env-{key}.ndjson.tmp"));
    let result = (|| {
        tc.export(project, &modules, &[], &export_path)?;
        let export = std::fs::read(&export_path)?;
        let export_format = lean::export_format(&export)?;
        // Unsafe/partial records are dropped, every unit's axiom closure is computed with proofs,
        // and the kernel-special names must all be clean leaves.
        let built = stmt::pubenv::build_public_env_with(&export, None, true)
            .map_err(|e| anyhow::anyhow!("public environment: {e}"))?;
        Ok::<_, anyhow::Error>(PublicEnv {
            root: built.tree.root(),
            export_format,
            axiom_whitelist: built.whitelist,
            leaves: built
                .tree
                .leaves()
                .iter()
                .map(|l| {
                    (
                        l.name.clone(),
                        hex::encode(&l.key),
                        hex::encode(l.digest),
                        l.axioms_ok,
                    )
                })
                .collect(),
            modules: modules.clone(),
            unsafe_records_dropped: built.stats.unsafe_records_dropped,
            unclean_units: built.stats.unclean_units.len(),
        })
    })();
    std::fs::remove_file(&export_path).ok();
    let env = result?;
    let tmp = cached.with_extension("json.tmp");
    std::fs::write(&tmp, serde_json::to_vec(&env)?)?;
    std::fs::rename(&tmp, &cached)?;
    Ok(env)
}

/// Build `challenge` and export `target` with its dependencies into `out`.
pub fn export_challenge(
    project: &Path,
    tc: &Toolchain,
    challenge: &Path,
    target: &str,
    out: &Path,
    log: &Path,
) -> Result<Vec<u8>> {
    let module = lean::module_name(project, challenge)?;
    tc.lake_build(project, std::slice::from_ref(&module), log, true)?;
    tc.export(project, &[module], &[target.to_string()], out)?;
    Ok(std::fs::read(out)?)
}

/// Units of `export` that use a public name but are not exactly the published unit: some member
/// names missing from the tree, or a different unit digest. Returns their first member names.
pub fn mismatched_public_units(tree: &PublicEnvTree, export: &[u8]) -> Result<Vec<String>> {
    let ef = stmt::parse_export(export)?;
    let a = stmt::canon::Analysis::new(&ef)?;
    let mut bad = Vec::new();
    for &(s, e, digest) in &a.units {
        let hits: Vec<_> = (s..e).filter_map(|i| tree.get(&a.keys[i])).collect();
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
    verifier_challenge: [u8; 32],
) -> Result<PublicStatement> {
    let format = lean::export_format(challenge_export)?;
    ensure!(
        format == env.export_format,
        "the challenge export is format {format}, the public environment {}",
        env.export_format
    );
    // A challenge unit that uses a public name must be exactly the published unit. Only
    // digests are compared: the challenge's own `sorry` legitimately reaches unclean public units.
    let bad = mismatched_public_units(&env.tree()?, challenge_export)?;
    ensure!(
        bad.is_empty(),
        "the challenge differs from the public environment for {} unit(s) (first: `{}`); was it \
         built against another toolchain or dependency revision?",
        bad.len(),
        bad.first().map(String::as_str).unwrap_or_default()
    );
    PublicStatement::expected(
        challenge_export,
        target,
        env.root,
        &env.axiom_whitelist,
        verifier_challenge,
    )
    .map_err(|e| anyhow::anyhow!("challenge: {e}"))
}

/// Appends `.ext` to a module path. `with_extension` would replace the last dot-separated part of
/// a name such as `Foo.«bar.baz»`.
fn with_ext(path: &Path, ext: &str) -> PathBuf {
    let mut s = path.as_os_str().to_owned();
    s.push(".");
    s.push(ext);
    PathBuf::from(s)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cache_key_moves_with_every_input() {
        let m = vec!["Init".to_string(), "Mathlib".to_string()];
        let base = cache_key("b", "Lean 4.36.0", "{}", "l", &m);
        assert_eq!(base, cache_key("b", "Lean 4.36.0", "{}", "l", &m));
        assert_ne!(base, cache_key("c", "Lean 4.36.0", "{}", "l", &m));
        assert_ne!(base, cache_key("b", "Lean 4.36.1", "{}", "l", &m));
        assert_ne!(base, cache_key("b", "Lean 4.36.0", "{\"x\":1}", "l", &m));
        assert_ne!(base, cache_key("b", "Lean 4.36.0", "{}", "l2", &m));
        assert_ne!(base, cache_key("b", "Lean 4.36.0", "{}", "l", &m[..1]));
        // Length-prefixed: moving a boundary changes the key.
        assert_ne!(
            cache_key("b", "a", "bc", "l", &m),
            cache_key("b", "ab", "c", "l", &m)
        );
    }

    #[test]
    fn local_modules_digest_follows_local_imports() {
        let dir = tempfile::tempdir().unwrap();
        let (lib, src) = (dir.path().join("lib"), dir.path().join("src"));
        std::fs::create_dir_all(lib.join("Sub")).unwrap();
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(lib.join("Defs.olean"), "defs").unwrap();
        std::fs::write(lib.join("Sub/Inner.olean"), "inner").unwrap();
        std::fs::write(src.join("Defs.lean"), "").unwrap();
        // Defs imports Sub.Inner (local) and Init (not in the project's build dir).
        let imports = |p: &Path| -> Result<Vec<String>> {
            Ok(if p.ends_with("Defs.lean") {
                vec!["Init".into(), "Sub.Inner".into()]
            } else {
                vec![]
            })
        };
        let m = vec!["Defs".to_string(), "Init".to_string()];
        let d = |m: &[String]| local_modules_digest(&lib, &src, m, imports).unwrap();
        let base = d(&m);
        assert_eq!(base, d(&m));
        // Only toolchain/package modules: nothing local.
        assert_eq!(d(&["Init".to_string()]), d(&[]));
        std::fs::write(lib.join("Defs.olean"), "defs2").unwrap();
        let edited = d(&m);
        assert_ne!(base, edited);
        // An edit to a transitively imported local module changes it too.
        std::fs::write(lib.join("Sub/Inner.olean"), "inner2").unwrap();
        assert_ne!(edited, d(&m));
        std::fs::write(lib.join("Defs.olean.private"), "p").unwrap();
        let with_private = d(&m);
        std::fs::write(lib.join("Defs.olean.private"), "q").unwrap();
        assert_ne!(with_private, d(&m));
    }

    #[test]
    fn hex32_roundtrip() {
        let b = [7u8; 32];
        assert_eq!(decode32(&stmt::hex32(&b)).unwrap(), b);
        assert!(decode32("0x1234").is_err());
        assert!(decode32("zz").is_err());
    }

    #[test]
    fn with_ext_keeps_dotted_last_component() {
        let p = with_ext(Path::new("lib/Foo/bar.baz"), "olean");
        assert_eq!(p, Path::new("lib/Foo/bar.baz.olean"));
    }
}
