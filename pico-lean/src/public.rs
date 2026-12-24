//! Everything a verifier derives from public material alone: the public environment (Lean core and
//! the project's lake dependencies, cached) and the expected `PublicStatement` for a challenge.

use std::path::{Path, PathBuf};

use anyhow::{ensure, Context, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::{
    advice::Kind,
    checker::Checker,
    lean::{self, Toolchain},
    stmt::{self, AxiomSpec, EnvLeaf, PublicEnvTree, PublicStatement},
};

/// Bumped whenever the cached file's meaning changes.
const CACHE_SCHEMA: &str = "pico-lean-public-env-v3";
const CACHE_MAGIC: &[u8; 5] = b"PLPE\x03";

/// The public environment, reduced to what proving and verifying need.
#[derive(Serialize, Deserialize)]
pub struct PublicEnv {
    pub root: [u8; 32],
    pub export_format: String,
    pub axiom_whitelist: Vec<AxiomSpec>,
    /// `(name, key bytes, unit digest bytes, axioms_ok)`, sorted by key.
    leaves: Vec<(String, Vec<u8>, [u8; 32], bool)>,
    pub modules: Vec<String>,
}

impl PublicEnv {
    pub fn leaf_count(&self) -> usize {
        self.leaves.len()
    }

    pub fn leaves(&self) -> Result<Vec<EnvLeaf>> {
        Ok(self
            .leaves
            .iter()
            .map(|(name, key, digest, axioms_ok)| EnvLeaf {
                name: name.clone(),
                key: key.clone(),
                digest: *digest,
                axioms_ok: *axioms_ok,
            })
            .collect())
    }

    pub fn tree(&self) -> Result<PublicEnvTree> {
        let tree = PublicEnvTree::new(self.leaves()?).map_err(anyhow::Error::msg)?;
        ensure!(
            tree.root() == self.root,
            "cached public environment is corrupt (root mismatch); rerun with --refresh-env"
        );
        Ok(tree)
    }

    fn encode_bin(&self) -> Vec<u8> {
        fn put_u32(out: &mut Vec<u8>, v: usize) {
            out.extend_from_slice(&u32::try_from(v).expect("length fits in u32").to_le_bytes());
        }
        fn put_bytes(out: &mut Vec<u8>, b: &[u8]) {
            put_u32(out, b.len());
            out.extend_from_slice(b);
        }
        let mut out = Vec::with_capacity(64 + self.leaves.len() * 80);
        out.extend_from_slice(CACHE_MAGIC);
        out.extend_from_slice(&self.root);
        put_bytes(&mut out, self.export_format.as_bytes());
        put_u32(&mut out, self.axiom_whitelist.len());
        for a in &self.axiom_whitelist {
            put_bytes(&mut out, a.name.as_bytes());
            out.extend_from_slice(&a.digest);
        }
        put_u32(&mut out, self.modules.len());
        for m in &self.modules {
            put_bytes(&mut out, m.as_bytes());
        }
        put_u32(&mut out, self.leaves.len());
        for (name, key, digest, axioms_ok) in &self.leaves {
            put_bytes(&mut out, name.as_bytes());
            put_bytes(&mut out, key);
            out.extend_from_slice(digest);
            out.push(u8::from(*axioms_ok));
        }
        out
    }

    fn decode_bin(b: &[u8]) -> Result<Self> {
        struct R<'a> {
            b: &'a [u8],
            pos: usize,
        }
        impl<'a> R<'a> {
            fn take(&mut self, n: usize) -> Result<&'a [u8]> {
                let end = self.pos.checked_add(n).context("cache: length overflow")?;
                ensure!(end <= self.b.len(), "cache: truncated");
                let s = &self.b[self.pos..end];
                self.pos = end;
                Ok(s)
            }
            fn u32(&mut self) -> Result<usize> {
                Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize)
            }
            fn bytes(&mut self) -> Result<Vec<u8>> {
                let n = self.u32()?;
                Ok(self.take(n)?.to_vec())
            }
            fn string(&mut self) -> Result<String> {
                let n = self.u32()?;
                let s = std::str::from_utf8(self.take(n)?)?;
                Ok(s.to_owned())
            }
            fn digest(&mut self) -> Result<[u8; 32]> {
                Ok(self.take(32)?.try_into().unwrap())
            }
            fn flag(&mut self) -> Result<bool> {
                match self.take(1)?[0] {
                    0 => Ok(false),
                    1 => Ok(true),
                    _ => anyhow::bail!("cache: bad bool"),
                }
            }
        }
        let mut r = R { b, pos: 0 };
        ensure!(r.take(5)? == CACHE_MAGIC, "cache: bad magic");
        let root = r.digest()?;
        let export_format = r.string()?;
        let n_axioms = r.u32()?;
        ensure!(n_axioms <= r.b.len() - r.pos, "cache: axiom count past end");
        let mut axiom_whitelist = Vec::with_capacity(n_axioms);
        for _ in 0..n_axioms {
            let name = r.string()?;
            let digest = r.digest()?;
            axiom_whitelist.push(AxiomSpec { name, digest });
        }
        let n_modules = r.u32()?;
        ensure!(
            n_modules <= r.b.len() - r.pos,
            "cache: module count past end"
        );
        let mut modules = Vec::with_capacity(n_modules);
        for _ in 0..n_modules {
            modules.push(r.string()?);
        }
        let n_leaves = r.u32()?;
        ensure!(
            n_leaves <= (r.b.len() - r.pos) / 33,
            "cache: leaf count past end"
        );
        let mut leaves = Vec::with_capacity(n_leaves);
        for _ in 0..n_leaves {
            let name = r.string()?;
            let key = r.bytes()?;
            let digest = r.digest()?;
            let axioms_ok = r.flag()?;
            leaves.push((name, key, digest, axioms_ok));
        }
        ensure!(r.pos == b.len(), "cache: trailing bytes");
        Ok(Self {
            root,
            export_format,
            axiom_whitelist,
            leaves,
            modules,
        })
    }
}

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

/// Cache key: binary, toolchain, lake manifest, the project's own public modules (see
/// [`local_modules_digest`]), module list and the statement format.
fn cache_key(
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

/// A package whose build outputs neither the manifest nor the toolchain version pins: the project
/// itself or a `path` dependency. `lib` is its build dir, `src` the root its sources sit under.
struct LocalPackage {
    lib: PathBuf,
    src: PathBuf,
    /// A `path` dependency: its modules are keyed by Lake's `.trace` files.
    traced: bool,
}

/// Digest of the modules in `modules` that live in a local package, and of the local modules they
/// import. Editing one must change the cache key.
///
/// A project module counts by its built `.olean` files, and its imports are followed through its
/// source. A module whose source is not under its package's `src` (a custom `srcDir`) has imports
/// this cannot follow, so its package's whole build dir is hashed instead. A path-dependency
/// module counts by its Lake `.trace`, which records the hashes of its outputs and of everything
/// it was built from, imports included: a large path dependency (a local Mathlib, say) then costs
/// one small read per module and no `lean --deps`. Without a trace it is treated like a project
/// module.
fn local_modules_digest(
    packages: &[LocalPackage],
    modules: &[String],
    imports: impl Fn(&Path) -> Result<Vec<String>>,
) -> Result<String> {
    let mut seen = std::collections::BTreeMap::new();
    let mut whole = std::collections::BTreeMap::new();
    let mut todo = modules.to_vec();
    while let Some(m) = todo.pop() {
        if seen.contains_key(&m) {
            continue;
        }
        let Some(rel) = lean::module_rel_path(&m) else {
            continue;
        };
        let mut home = None;
        for (i, p) in packages.iter().enumerate() {
            if exists(&with_ext(&p.lib.join(&rel), "olean"))? {
                home = Some((i, p));
                break;
            }
        }
        let Some((i, package)) = home else {
            continue;
        };
        let mut h = Sha256::new();
        let trace = with_ext(&package.lib.join(&rel), "trace");
        if package.traced && exists(&trace)? {
            hash_file_if_present(&mut h, "trace", &trace)?;
            seen.insert(m, hex::encode(h.finalize()));
            continue;
        }
        for ext in ["olean", "olean.private", "olean.server"] {
            hash_file_if_present(&mut h, ext, &with_ext(&package.lib.join(&rel), ext))?;
        }
        seen.insert(m, hex::encode(h.finalize()));
        let source = with_ext(&package.src.join(&rel), "lean");
        if exists(&source)? {
            todo.extend(imports(&source)?);
        } else if let std::collections::btree_map::Entry::Vacant(e) = whole.entry(i) {
            e.insert(build_dir_digest(&package.lib)?);
        }
    }
    let mut h = Sha256::new();
    for (m, d) in &seen {
        h.update((m.len() as u64).to_le_bytes());
        h.update(m.as_bytes());
        h.update(d.as_bytes());
    }
    for (i, d) in &whole {
        h.update((*i as u64).to_le_bytes());
        h.update(d.as_bytes());
    }
    Ok(hex::encode(h.finalize()))
}

/// Every `.olean*` file under `lib`, by relative path. Symlinked directories are followed (Lake
/// does not make them, but a hand-built tree may), each real directory once.
fn build_dir_digest(lib: &Path) -> Result<String> {
    let mut files = Vec::new();
    let mut visited = std::collections::BTreeSet::new();
    let mut dirs = vec![lib.to_path_buf()];
    while let Some(d) = dirs.pop() {
        let real = d
            .canonicalize()
            .with_context(|| format!("cannot read `{}`", d.display()))?;
        if !visited.insert(real) {
            continue;
        }
        for e in std::fs::read_dir(&d).with_context(|| format!("cannot read `{}`", d.display()))? {
            let e = e?;
            let path = e.path();
            // `metadata` follows a symlink, so a linked directory is walked like a real one.
            let meta = std::fs::metadata(&path)
                .with_context(|| format!("cannot read `{}`", path.display()))?;
            if meta.is_dir() {
                dirs.push(path);
            } else if e.file_name().to_string_lossy().contains(".olean") {
                files.push(path);
            }
        }
    }
    files.sort();
    let mut h = Sha256::new();
    for f in &files {
        let rel = f.strip_prefix(lib)?.to_string_lossy();
        hash_file_if_present(&mut h, &rel, f)?;
    }
    Ok(hex::encode(h.finalize()))
}

/// Hash `tag`, length and bytes of `path` if it exists. Only a missing file counts as absent;
/// any other IO error is an error, so an unreadable build dir cannot weaken the key.
fn hash_file_if_present(h: &mut Sha256, tag: &str, path: &Path) -> Result<()> {
    if exists(path)? {
        let bytes =
            std::fs::read(path).with_context(|| format!("cannot read `{}`", path.display()))?;
        h.update((tag.len() as u64).to_le_bytes());
        h.update(tag.as_bytes());
        h.update((bytes.len() as u64).to_le_bytes());
        h.update(&bytes);
    }
    Ok(())
}

/// Whether `path` is a file; NotFound (or a path component that is not a directory) is `false`,
/// other IO errors are errors.
fn exists(path: &Path) -> Result<bool> {
    use std::io::ErrorKind::{NotADirectory, NotFound};
    match std::fs::metadata(path) {
        Ok(m) => Ok(m.is_file()),
        Err(e) if matches!(e.kind(), NotFound | NotADirectory) => Ok(false),
        Err(e) => Err(e).with_context(|| format!("cannot read `{}`", path.display())),
    }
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
    let mut targets = vec![lean::module_name(project, challenge)?];
    // Toolchain modules are prebuilt and are not lake targets; they stay in `modules` below.
    targets.extend(
        args.public_modules
            .iter()
            .filter(|m| !tc.ships_module(m))
            .cloned(),
    );
    // One log per run: concurrent runs share the cache dir.
    let log = dir.join(format!("lake-public-{}.log", std::process::id()));
    tc.lake_build(project, &targets, &log, true)?;
    std::fs::remove_file(&log).ok();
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
    let mut local = vec![LocalPackage {
        lib: project.join(".lake/build/lib/lean"),
        src: project.to_path_buf(),
        traced: false,
    }];
    for dep in lean::dependencies(project)? {
        if dep.is_path {
            local.push(LocalPackage {
                lib: dep.root.join(".lake/build/lib/lean"),
                src: dep.root,
                traced: true,
            });
        }
    }
    let local = local_modules_digest(&local, &modules, |src| tc.direct_imports(project, src))?;
    let key = cache_key(&binary_id()?, &tc.version, &manifest, &local, &modules);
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

    eprintln!(
        "exporting the public environment ({} module(s)); cached afterwards in {}",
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
        tc.export(project, &modules, &[], &export_path)?;
        let export = std::fs::read(&export_path)?;
        let export_format = stmt::export_format_version(&export)?;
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
                .map(|l| (l.name.clone(), l.key.clone(), l.digest, l.axioms_ok))
                .collect(),
            modules: modules.clone(),
        })
    })();
    drop(export_file);
    let env = result?;
    let mut tmp = tempfile::Builder::new()
        .prefix(&format!("env-{key}."))
        .suffix(".bin.tmp")
        .tempfile_in(&dir)?;
    std::io::Write::write_all(&mut tmp, &env.encode_bin())?;
    tmp.persist(&cached)
        .with_context(|| format!("cannot write `{}`", cached.display()))?;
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

/// A fresh private scratch directory (unpredictable name, owner-only), removed on drop.
pub fn scratch_dir() -> Result<tempfile::TempDir> {
    Ok(tempfile::Builder::new().prefix("pico-lean-").tempdir()?)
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
    let tc = Toolchain::locate(&project)?;
    let scratch = scratch_dir()?;
    let log = challenge_log()?;
    let challenge_export = export_challenge(
        &project,
        &tc,
        challenge,
        target,
        &scratch.path().join("challenge.ndjson"),
        &log,
    )?;
    // Kept only when the build failed, for the path the error names.
    std::fs::remove_file(&log).ok();
    let env = public_env(&project, &tc, challenge, env_args)?;
    let statement = checker.stamp(expected_statement(&challenge_export, target, &env)?);
    Ok(Expectation {
        challenge_export,
        statement,
    })
}

/// Units of `export` that use a public name but are not exactly the published unit: some member
/// names missing from the tree, or a different unit digest. Returns their first member names.
fn mismatched_public_units(tree: &PublicEnvTree, export: &[u8]) -> Result<Vec<String>> {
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
) -> Result<PublicStatement> {
    let format = stmt::export_format_version(challenge_export)?;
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

    fn pkg(root: &Path) -> LocalPackage {
        LocalPackage {
            lib: root.join("lib"),
            src: root.join("src"),
            traced: false,
        }
    }

    #[test]
    fn local_modules_digest_follows_local_imports() {
        let dir = tempfile::tempdir().unwrap();
        let p = pkg(dir.path());
        let (lib, src) = (p.lib.clone(), p.src.clone());
        std::fs::create_dir_all(lib.join("Sub")).unwrap();
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(lib.join("Defs.olean"), "defs").unwrap();
        std::fs::write(lib.join("Sub/Inner.olean"), "inner").unwrap();
        std::fs::write(src.join("Defs.lean"), "").unwrap();
        std::fs::create_dir_all(src.join("Sub")).unwrap();
        std::fs::write(src.join("Sub/Inner.lean"), "").unwrap();
        // Defs imports Sub.Inner (local) and Init (not in the project's build dir).
        let imports = |p: &Path| -> Result<Vec<String>> {
            Ok(if p.ends_with("Defs.lean") {
                vec!["Init".into(), "Sub.Inner".into()]
            } else {
                vec![]
            })
        };
        let m = vec!["Defs".to_string(), "Init".to_string()];
        let pkgs = [p];
        let d = |m: &[String]| local_modules_digest(&pkgs, m, imports).unwrap();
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
    fn local_modules_digest_covers_path_dependencies_without_traces() {
        let (a, b) = (tempfile::tempdir().unwrap(), tempfile::tempdir().unwrap());
        let (project, dep) = (pkg(a.path()), pkg(b.path()));
        for p in [&project, &dep] {
            std::fs::create_dir_all(&p.lib).unwrap();
            std::fs::create_dir_all(&p.src).unwrap();
        }
        std::fs::write(project.lib.join("Challenge.olean"), "c").unwrap();
        std::fs::write(project.src.join("Challenge.lean"), "").unwrap();
        std::fs::write(dep.lib.join("Dep.olean"), "d").unwrap();
        std::fs::write(dep.src.join("Dep.lean"), "").unwrap();
        std::fs::write(dep.lib.join("Inner.olean"), "i").unwrap();
        std::fs::write(dep.src.join("Inner.lean"), "").unwrap();
        let imports = |p: &Path| -> Result<Vec<String>> {
            Ok(if p.ends_with("Dep.lean") {
                vec!["Inner".into()]
            } else {
                vec![]
            })
        };
        let pkgs = [project, dep];
        let m = vec!["Challenge".to_string(), "Dep".to_string()];
        let d = || local_modules_digest(&pkgs, &m, imports).unwrap();
        let base = d();
        std::fs::write(pkgs[1].lib.join("Dep.olean"), "d2").unwrap();
        let edited = d();
        assert_ne!(base, edited);
        // A module the path dependency imports itself.
        std::fs::write(pkgs[1].lib.join("Inner.olean"), "i2").unwrap();
        assert_ne!(edited, d());
    }

    #[test]
    fn path_dependency_modules_count_by_their_lake_trace() {
        let (a, b) = (tempfile::tempdir().unwrap(), tempfile::tempdir().unwrap());
        let project = pkg(a.path());
        let dep = LocalPackage {
            traced: true,
            ..pkg(b.path())
        };
        for p in [&project, &dep] {
            std::fs::create_dir_all(&p.lib).unwrap();
            std::fs::create_dir_all(&p.src).unwrap();
        }
        std::fs::write(project.lib.join("Challenge.olean"), "c").unwrap();
        std::fs::write(project.src.join("Challenge.lean"), "").unwrap();
        std::fs::write(dep.lib.join("Dep.olean"), "d").unwrap();
        std::fs::write(dep.lib.join("Dep.trace"), "t").unwrap();
        std::fs::write(dep.src.join("Dep.lean"), "").unwrap();
        // The trace covers Dep's imports: its source is never read.
        let imports = |p: &Path| -> Result<Vec<String>> {
            assert!(
                !p.ends_with("Dep.lean"),
                "followed a traced module's imports"
            );
            Ok(if p.ends_with("Challenge.lean") {
                vec!["Dep".into()]
            } else {
                vec![]
            })
        };
        let pkgs = [project, dep];
        let m = vec!["Challenge".to_string()];
        let d = || local_modules_digest(&pkgs, &m, imports).unwrap();
        let base = d();
        std::fs::write(pkgs[1].lib.join("Dep.trace"), "t2").unwrap();
        assert_ne!(base, d());
    }

    #[test]
    fn a_path_component_that_is_a_file_counts_as_absent() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("f"), "").unwrap();
        assert!(!exists(&dir.path().join("f/x.olean")).unwrap());
    }

    #[cfg(unix)]
    #[test]
    fn build_dir_digest_follows_symlinked_dirs_once() {
        let dir = tempfile::tempdir().unwrap();
        let lib = dir.path().join("lib");
        let real = dir.path().join("real");
        std::fs::create_dir_all(&lib).unwrap();
        std::fs::create_dir_all(&real).unwrap();
        std::fs::write(real.join("M.olean"), "m").unwrap();
        std::os::unix::fs::symlink(&real, lib.join("Sub")).unwrap();
        // A loop back to the root is walked once.
        std::os::unix::fs::symlink(&lib, lib.join("Loop")).unwrap();
        let base = build_dir_digest(&lib).unwrap();
        std::fs::write(real.join("M.olean"), "m2").unwrap();
        assert_ne!(base, build_dir_digest(&lib).unwrap());
    }

    #[test]
    fn local_modules_digest_without_source_hashes_whole_build_dir() {
        let dir = tempfile::tempdir().unwrap();
        let p = pkg(dir.path());
        std::fs::create_dir_all(p.lib.join("Sub")).unwrap();
        std::fs::create_dir_all(&p.src).unwrap();
        // `Defs.lean` sits elsewhere (a custom srcDir): its imports cannot be followed.
        std::fs::write(p.lib.join("Defs.olean"), "defs").unwrap();
        std::fs::write(p.lib.join("Sub/Inner.olean"), "inner").unwrap();
        let pkgs = [p];
        let m = vec!["Defs".to_string()];
        let d = || local_modules_digest(&pkgs, &m, |_| Ok(vec![])).unwrap();
        let base = d();
        std::fs::write(pkgs[0].lib.join("Sub/Inner.olean"), "inner2").unwrap();
        assert_ne!(base, d());
    }

    #[cfg(unix)]
    #[test]
    fn local_modules_digest_fails_on_unreadable_build_dir() {
        use std::os::unix::fs::PermissionsExt;
        let dir = tempfile::tempdir().unwrap();
        let p = pkg(dir.path());
        std::fs::create_dir_all(&p.lib).unwrap();
        std::fs::write(p.lib.join("Defs.olean"), "defs").unwrap();
        std::fs::set_permissions(&p.lib, std::fs::Permissions::from_mode(0o000)).unwrap();
        let probe = std::fs::metadata(p.lib.join("Defs.olean"));
        let r = local_modules_digest(&[p], &["Defs".to_string()], |_| Ok(vec![]));
        std::fs::set_permissions(
            dir.path().join("lib"),
            std::fs::Permissions::from_mode(0o755),
        )
        .unwrap();
        // Running as root bypasses permissions; nothing to check then.
        if probe.is_err() {
            assert!(r.is_err());
        }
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
    fn with_ext_keeps_dotted_last_component() {
        let p = with_ext(Path::new("lib/Foo/bar.baz"), "olean");
        assert_eq!(p, Path::new("lib/Foo/bar.baz.olean"));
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
            leaves: tree
                .leaves()
                .iter()
                .map(|l| (l.name.clone(), l.key.clone(), l.digest, l.axioms_ok))
                .collect(),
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
}
