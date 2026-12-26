//! The Lean side: the lake project, the pinned toolchain, `lake build` and the toolchain's own
//! `leanexport`.

use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs::File,
    path::{Component, Path, PathBuf},
    process::{Command, Stdio},
};

use anyhow::{anyhow, bail, ensure, Context, Result};
use serde::Deserialize;

use crate::advice::{Kind, RefusedAs};

/// The one toolchain this tool accepts: its built-in exporter writes format 3.1.0, which the
/// pinned nanoda parses.
pub const LEAN_TOOLCHAIN: &str = "leanprover/lean4:v4.36.0";

/// The nearest ancestor of `start` holding a lakefile, or `explicit` if given.
pub fn find_project(start: &Path, explicit: Option<&Path>) -> Result<PathBuf> {
    if let Some(dir) = explicit {
        let dir = dir
            .canonicalize()
            .with_context(|| format!("project `{}`", dir.display()))?;
        ensure!(
            has_lakefile(&dir),
            "`{}` has no lakefile.lean or lakefile.toml",
            dir.display()
        );
        return Ok(dir);
    }
    let start = start
        .canonicalize()
        .with_context(|| format!("`{}`", start.display()))?;
    start
        .ancestors()
        .find(|d| has_lakefile(d))
        .map(Path::to_path_buf)
        .with_context(|| {
            format!(
                "no lake project (lakefile.lean / lakefile.toml) above `{}`; pass --project",
                start.display()
            )
        })
}

fn has_lakefile(dir: &Path) -> bool {
    dir.join("lakefile.lean").is_file() || dir.join("lakefile.toml").is_file()
}

/// Accept exactly [`LEAN_TOOLCHAIN`] in a `lean-toolchain` file's contents.
fn check_toolchain_pin(contents: &str) -> Result<()> {
    let pin = contents.trim();
    ensure!(
        pin == LEAN_TOOLCHAIN,
        "lean-toolchain pins `{pin}`, but pico-lean supports only `{LEAN_TOOLCHAIN}` (its built-in \
         leanexport writes export format 3.1.0, the one the in-guest checker reads). Change the \
         project's lean-toolchain to `{LEAN_TOOLCHAIN}`"
    );
    Ok(())
}

/// A Lean file of the project that a command names: the Challenge, or the proof file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProjectFile {
    /// The file's path from the project root.
    rel: PathBuf,
    /// The module name that path stands for, `A/B/C.lean` → `A.B.C`: the name `leanexport` is
    /// given.
    pub module: String,
}

impl ProjectFile {
    /// `file`, which must be inside `project`.
    pub fn new(project: &Path, file: &Path) -> Result<Self> {
        let file = file
            .canonicalize()
            .with_context(|| format!("`{}`", file.display()))?;
        let rel = file.strip_prefix(project).with_context(|| {
            format!(
                "`{}` is not inside the lake project `{}`",
                file.display(),
                project.display()
            )
        })?;
        Ok(Self {
            module: module_name_of_relative(rel)?,
            rel: rel.to_path_buf(),
        })
    }

    /// The file as a target of `lake build`: the module whose source it is.
    fn target(&self) -> LakeTarget {
        // With the leading `./` Lake reads the spec as a path, whatever its first character is.
        // Where no module has that source, Lake goes on to read a bare `Challenge.lean` as a
        // target name, the library or the module `Challenge.lean` of any package, and
        // `./Challenge.lean` only as the target `Challenge.lean` of a package named `.`.
        LakeTarget(format!("./{}", self.rel.display()))
    }

    /// Where Lake has to build the file's module: its place in the project's own library
    /// directory.
    fn olean(&self, project: &Path) -> Result<PathBuf> {
        let rel = module_rel_path(&self.module)
            .with_context(|| format!("`{}` is not a module name", self.module))?;
        let mut path = own_lib(project).join(rel).into_os_string();
        // Appended: `with_extension` would replace the last part of a name such as
        // `Foo.«bar.baz»`.
        path.push(".olean");
        Ok(PathBuf::from(path))
    }
}

impl std::fmt::Display for ProjectFile {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.rel.display())
    }
}

/// A target of `lake build` in one of the two spellings this tool uses, and never a bare name:
/// Lake takes a bare name for a library or an executable of any package of the workspace, a
/// dependency's included, before it takes it for a module. `+NAME` is a module and nothing
/// else. `./<path>` is the module whose source is that file, if a module has that source; what
/// Lake reads it as otherwise is at [`ProjectFile::target`], and is why a build of a file is
/// followed by the question what was built ([`Toolchain::build`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LakeTarget(String);

impl LakeTarget {
    /// The module `name`, of whichever package of the workspace has it: never a library or an
    /// executable that carries the name.
    pub fn module(name: &str) -> Self {
        Self(format!("+{name}"))
    }
}

impl std::fmt::Display for LakeTarget {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

/// The inverse of [`module_name_of_relative`]: `A.«b.c».D` → `A/b.c/D` (no extension), or `None`
/// if `module` is not a well-formed name.
pub fn module_rel_path(module: &str) -> Option<PathBuf> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut quoted = false;
    for c in module.chars() {
        match c {
            '«' if !quoted && cur.is_empty() => quoted = true,
            '»' if quoted => quoted = false,
            '.' if !quoted => parts.push(std::mem::take(&mut cur)),
            '/' | '\\' => return None,
            _ => cur.push(c),
        }
    }
    parts.push(cur);
    if quoted || parts.iter().any(|p| p.is_empty() || p == "." || p == "..") {
        return None;
    }
    Some(parts.iter().collect())
}

fn module_name_of_relative(rel: &Path) -> Result<String> {
    ensure!(
        rel.extension().is_some_and(|e| e == "lean"),
        "`{}` is not a .lean file",
        rel.display()
    );
    let stem = rel.with_extension("");
    let mut parts = Vec::new();
    for c in stem.components() {
        let Component::Normal(s) = c else {
            bail!("`{}`: unexpected path component", rel.display());
        };
        let s = s.to_str().context("module path is not UTF-8")?;
        ensure!(
            !s.is_empty() && !s.contains(['«', '»']) && !s.contains(char::is_whitespace),
            "`{}` does not map to a Lean module name",
            rel.display()
        );
        parts.push(escape_component(s));
    }
    ensure!(!parts.is_empty(), "empty module path");
    Ok(parts.join("."))
}

/// A module-name component as Lean writes it: «»-quoted unless it is a plain identifier
/// (so `12.34/5.lean` is `«12.34».«5»`, not the three components `12`, `34`, `5`).
fn escape_component(s: &str) -> String {
    let mut cs = s.chars();
    let plain = cs.next().is_some_and(|c| c.is_alphabetic() || c == '_')
        && cs.all(|c| c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?'));
    if plain {
        s.to_string()
    } else {
        format!("«{s}»")
    }
}

/// The suffixes Lean reads the compiled files of one module by, in the order Lake lists the
/// files (Lean's `ImportArtifacts`): the `.olean` and the two further parts of a module of
/// the module system, then the two files of its IR.
const ARTIFACT_SUFFIXES: [&[&str]; 2] = [
    &["olean", "olean.server", "olean.private"],
    &["ir.sig", "ir"],
];

/// The compiled modules an export reads, as Lake names them: for each module its files, each
/// under the suffix Lean reads it by. `leanexport` and `lean --deps` find a module by its
/// name, so they are shown these files and no directory of the workspace ([`ModuleDir`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Named {
    modules: BTreeMap<String, BTreeMap<&'static str, PathBuf>>,
}

impl Named {
    /// Add `module` with `files`, Lake's list for it. A module that is named twice has one
    /// set of files: a later list may add a part that an earlier one lacks, and names the
    /// same file for every part both have.
    fn add(&mut self, module: &str, files: &[Vec<PathBuf>]) -> Result<()> {
        ensure!(
            module_rel_path(module).is_some(),
            "Lake names files for `{module}`, which is no module name"
        );
        ensure!(
            files.first().is_some_and(|parts| !parts.is_empty()),
            "Lake names no `.olean` for the module `{module}`"
        );
        ensure!(
            files.len() <= ARTIFACT_SUFFIXES.len()
                && files
                    .iter()
                    .zip(ARTIFACT_SUFFIXES)
                    .all(|(parts, suffixes)| parts.len() <= suffixes.len()),
            "Lake names more files for the module `{module}` than a module has"
        );
        let known = self.modules.entry(module.to_string()).or_default();
        for (parts, suffixes) in files.iter().zip(ARTIFACT_SUFFIXES) {
            for (file, &suffix) in parts.iter().zip(suffixes) {
                match known.get(suffix) {
                    Some(earlier) if earlier != file => bail!(
                        "Lake names two files as the `.{suffix}` of the module `{module}`: \
                         `{}` and `{}`",
                        earlier.display(),
                        file.display()
                    ),
                    Some(_) => {}
                    None => {
                        known.insert(suffix, file.clone());
                    }
                }
            }
        }
        Ok(())
    }

    /// The modules that a setup lists, from its JSON: for the tests of what is done with a
    /// list.
    #[cfg(test)]
    pub fn of_setup(setup: &str) -> Result<Self> {
        let setup: Setup = serde_json::from_str(setup)?;
        let mut named = Self::default();
        for (module, files) in &setup.import_arts {
            named.add(module, files)?;
        }
        Ok(named)
    }

    /// The `.olean` Lake names for `module`.
    fn olean(&self, module: &str) -> Option<&Path> {
        Some(self.modules.get(module)?.get("olean")?.as_path())
    }

    /// The names of the modules.
    pub fn modules(&self) -> impl Iterator<Item = &str> {
        self.modules.keys().map(String::as_str)
    }

    /// Every file, as `(module, suffix, file)`, in the order of the module names.
    pub fn files(&self) -> impl Iterator<Item = (&str, &'static str, &Path)> {
        self.modules.iter().flat_map(|(module, files)| {
            files
                .iter()
                .map(move |(suffix, file)| (module.as_str(), *suffix, file.as_path()))
        })
    }

    /// Show every file in `dir`, at the path its module name gives: `A.B` with the suffix
    /// `olean` at `A/B.olean`. A file is shown by a link to it, and a whole directory by one
    /// link where a directory of a package's library is what `dir` is to show at that place
    /// ([`Shown::mirrors`]): a closure over Mathlib is tens of thousands of files, in a
    /// handful of such directories.
    fn link_into(&self, dir: &Path) -> Result<()> {
        use rayon::prelude::*;
        let mut top = Shown::default();
        for (module, files) in &self.modules {
            let rel = module_rel_path(module)
                .with_context(|| format!("`{module}` is not a module name"))?;
            let mut parts: Vec<_> = rel.iter().collect();
            let last = parts
                .pop()
                .with_context(|| format!("`{module}` is not a module name"))?;
            let mut at = &mut top;
            for part in parts {
                at = at.dirs.entry(part.to_os_string()).or_default();
            }
            for (suffix, file) in files {
                // Appended, as in [`ProjectFile::olean`].
                let mut name = last.to_os_string();
                name.push(".");
                name.push(suffix);
                at.files
                    .insert(name, (module.as_str(), *suffix, file.as_path()));
            }
        }
        let mut links = Vec::new();
        top.make(dir, &mut links)?;
        links
            .par_iter()
            .try_for_each(|(link, (module, suffix, file))| {
                ensure!(
                    file.is_file(),
                    "Lake names `{}` as the `.{suffix}` of the module `{module}`, and no such \
                     file is there",
                    file.display()
                );
                std::os::unix::fs::symlink(file, link).with_context(|| {
                    format!(
                        "cannot link `{}` as the `.{suffix}` of the module `{module}`",
                        file.display()
                    )
                })
            })
    }
}

/// A file a [`ModuleDir`] shows: the module it is a part of, the suffix Lean reads it by, and
/// the file Lake named.
type ShownFile<'a> = (&'a str, &'static str, &'a Path);

/// What a directory of a [`ModuleDir`] shows: files of modules, each under the name Lean
/// reads it by, and directories.
#[derive(Default)]
struct Shown<'a> {
    files: BTreeMap<OsString, ShownFile<'a>>,
    dirs: BTreeMap<OsString, Shown<'a>>,
}

impl<'a> Shown<'a> {
    /// The directory of a package's library that is this one: it has every file of `self`
    /// under its name and every directory of `self` likewise, and besides them, down to its
    /// last subdirectory, no compiled module and no link. A link to that directory shows the
    /// compiled modules that links to the files would show, and no other. `None` where there
    /// is no such directory: a compiled file that Lake did not name is left in it, or the
    /// files are those of two packages under one root name.
    fn mirrors(&self) -> Option<PathBuf> {
        let dir = match (self.files.values().next(), self.dirs.values().next()) {
            (Some((_, _, file)), _) => file.parent()?.to_path_buf(),
            (None, Some(sub)) => sub.mirrors()?.parent()?.to_path_buf(),
            (None, None) => return None,
        };
        let same_files = self
            .files
            .iter()
            .all(|(name, (_, _, file))| **file == dir.join(name));
        let same_dirs = self
            .dirs
            .iter()
            .all(|(name, sub)| sub.mirrors() == Some(dir.join(name)));
        if !same_files || !same_dirs {
            return None;
        }
        let mut found = 0;
        for entry in std::fs::read_dir(&dir).ok()? {
            let entry = entry.ok()?;
            let (name, kind) = (entry.file_name(), entry.file_type().ok()?);
            if kind.is_dir() {
                if !self.dirs.contains_key(&name) && holds_compiled_files(&entry.path()) {
                    return None;
                }
            } else if !kind.is_file() {
                // A link, or what is no file: what it would show is not looked into.
                return None;
            } else if self.files.contains_key(&name) {
                found += 1;
            } else if is_compiled_file(&name) {
                return None;
            }
        }
        (found == self.files.len()).then_some(dir)
    }

    /// Make in `dir`, which is there, the directories of `self`: one link for a directory
    /// that a directory of a package's library is ([`Shown::mirrors`]), a directory of its
    /// own for any other. The files that are then to be linked one by one are added to
    /// `links`, each with the place of its link.
    fn make(&self, dir: &Path, links: &mut Vec<(PathBuf, ShownFile<'a>)>) -> Result<()> {
        for (name, sub) in &self.dirs {
            let at = dir.join(name);
            match sub.mirrors() {
                Some(whole) => std::os::unix::fs::symlink(&whole, &at).with_context(|| {
                    format!("cannot link `{}` as `{}`", whole.display(), at.display())
                })?,
                None => {
                    std::fs::create_dir(&at)
                        .with_context(|| format!("cannot create `{}`", at.display()))?;
                    sub.make(&at, links)?;
                }
            }
        }
        links.extend(
            self.files
                .iter()
                .map(|(name, file)| (dir.join(name), *file)),
        );
        Ok(())
    }
}

/// Whether `name` is the name of a file Lean reads a module from: it ends with one of
/// [`ARTIFACT_SUFFIXES`], whatever the case of the letters. A name that cannot be read as
/// text counts as one.
fn is_compiled_file(name: &std::ffi::OsStr) -> bool {
    let Some(name) = name.to_str() else {
        return true;
    };
    let name = name.to_lowercase();
    ARTIFACT_SUFFIXES
        .iter()
        .flat_map(|suffixes| suffixes.iter())
        .any(|suffix| name.ends_with(&format!(".{suffix}")))
}

/// Whether `dir` has, at any depth, a file Lean reads a module from ([`is_compiled_file`]).
/// A link in it, and what cannot be read, count as one.
fn holds_compiled_files(dir: &Path) -> bool {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return true;
    };
    for entry in entries {
        let Ok(entry) = entry else {
            return true;
        };
        let compiled = match entry.file_type() {
            Ok(kind) if kind.is_dir() => holds_compiled_files(&entry.path()),
            Ok(kind) if kind.is_file() => is_compiled_file(&entry.file_name()),
            _ => true,
        };
        if compiled {
            return true;
        }
    }
    false
}

/// A directory that shows the compiled modules of a [`Named`] and no other, each at the
/// path its name gives: the whole `LEAN_PATH` of `leanexport` and of `lean --deps`. What it
/// holds are links: to the files Lake named, and to whole directories of a package's library
/// that hold no compiled module besides the named ones ([`Named::link_into`]). The directory
/// is the owner's alone, and is removed when this is dropped; what a run that was killed left
/// is removed by a later one ([`ModuleDir::at`], [`ModuleDir::in_dir`]).
#[derive(Debug)]
pub struct ModuleDir {
    dir: PathBuf,
    /// The directory itself, locked for as long as it is in use: what tells a later run that
    /// it is nobody's ([`ModuleDir::in_dir`]). `None` for a directory with a fixed place, and
    /// on a file system without locks.
    _held: Option<File>,
}

/// The start of the name of a [`ModuleDir`] that [`ModuleDir::in_dir`] makes.
const MODULE_DIR_PREFIX: &str = "modules-";

impl ModuleDir {
    /// The directory `dir` for `named`, in place of whatever an earlier run left there. The
    /// caller is the only one that works there: `prove`, under the lock of its output
    /// directory.
    pub fn at(dir: PathBuf, named: &Named) -> Result<Self> {
        match std::fs::remove_dir_all(&dir) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                return Err(e).with_context(|| format!("cannot remove `{}`", dir.display()))
            }
            _ => {}
        }
        make_private_dir(&dir)?;
        let made = Self {
            dir: in_full(&dir)?,
            _held: None,
        };
        named.link_into(&made.dir)?;
        Ok(made)
    }

    /// A directory for `named` under `parent`, which runs share: one of this run's own, held
    /// under a lock. The directories of runs that have ended without removing theirs are
    /// removed first.
    pub fn in_dir(parent: &Path, named: &Named) -> Result<Self> {
        use std::os::unix::fs::PermissionsExt;
        remove_unheld_module_dirs(parent);
        loop {
            let dir = tempfile::Builder::new()
                .prefix(MODULE_DIR_PREFIX)
                .permissions(std::fs::Permissions::from_mode(0o700))
                .tempdir_in(parent)
                .with_context(|| format!("cannot create a directory in `{}`", parent.display()))?
                .keep();
            // A run that is clearing up can hold the lock for a moment, and then removes the
            // directory: this one is made again.
            let held = File::open(&dir).ok().filter(|d| d.lock().is_ok());
            if held.is_some() && !dir.is_dir() {
                continue;
            }
            let made = Self {
                dir: in_full(&dir)?,
                _held: held,
            };
            named.link_into(&made.dir)?;
            return Ok(made);
        }
    }

    /// The directory, as `LEAN_PATH` takes it.
    pub fn path(&self) -> &Path {
        &self.dir
    }
}

impl Drop for ModuleDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// The path of the directory `dir` that does not depend on the directory a command runs in:
/// `leanexport` and `lean` run in the project's.
fn in_full(dir: &Path) -> Result<PathBuf> {
    dir.canonicalize()
        .with_context(|| format!("cannot read `{}`", dir.display()))
}

/// Make the directory `dir`, for its owner alone.
fn make_private_dir(dir: &Path) -> Result<()> {
    use std::os::unix::fs::DirBuilderExt;
    std::fs::DirBuilder::new()
        .mode(0o700)
        .create(dir)
        .with_context(|| format!("cannot create `{}`", dir.display()))
}

/// Remove the directories under `parent` that [`ModuleDir::in_dir`] made and that no run
/// holds: a run that is alive holds the lock of its own. Where a lock cannot be asked for,
/// nothing is removed.
fn remove_unheld_module_dirs(parent: &Path) {
    let Ok(entries) = std::fs::read_dir(parent) else {
        return;
    };
    for entry in entries.flatten() {
        let is_one = entry
            .file_name()
            .to_str()
            .is_some_and(|name| name.starts_with(MODULE_DIR_PREFIX));
        let path = entry.path();
        if !is_one || !entry.file_type().is_ok_and(|t| t.is_dir()) {
            continue;
        }
        if let Ok(dir) = File::open(&path) {
            if dir.try_lock().is_ok() {
                let _ = std::fs::remove_dir_all(&path);
            }
        }
    }
}

/// Whether the toolchain library `lib` holds `module`'s `.olean`.
fn toolchain_has_module(lib: &Path, module: &str) -> bool {
    let parts: Vec<&str> = module.split('.').collect();
    let plain = parts.iter().all(|p| {
        let mut cs = p.chars();
        cs.next().is_some_and(|c| c.is_alphabetic() || c == '_')
            && cs.all(|c| c.is_alphanumeric() || c == '_')
    });
    plain && lib.join(format!("{}.olean", parts.join("/"))).is_file()
}

/// The pinned toolchain as installed by elan.
pub struct Toolchain {
    pub bin: PathBuf,
    /// `lean --version`, part of the public-environment cache key.
    pub version: String,
    /// Where [`Toolchain::compile_from_source`] was asked for: the directory this run gives
    /// Lake as its artifact cache, which is empty and this run's alone.
    lake_cache: Option<tempfile::TempDir>,
}

impl Toolchain {
    pub fn locate(project: &Path) -> Result<Self> {
        let pin = std::fs::read_to_string(project.join("lean-toolchain"))
            .with_context(|| format!("no lean-toolchain in `{}`", project.display()))?;
        check_toolchain_pin(&pin).refused_as(Kind::Toolchain)?;
        let out = Command::new("elan")
            .args(["which", "lean"])
            .current_dir(project)
            .output()
            .context("cannot run `elan`; install elan (https://github.com/leanprover/elan)")?;
        ensure!(
            out.status.success(),
            "`elan which lean` failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        );
        let lean = PathBuf::from(String::from_utf8(out.stdout)?.trim());
        let bin = lean
            .parent()
            .context("lean has no parent dir")?
            .to_path_buf();
        ensure!(
            bin.join("leanexport").is_file(),
            "`{}` has no leanexport; the toolchain is not a complete {LEAN_TOOLCHAIN} install",
            bin.display()
        );
        let v = Command::new(&lean).arg("--version").output()?;
        let version = String::from_utf8_lossy(&v.stdout).trim().to_string();
        ensure!(
            version.contains("4.36.0"),
            "`{}` reports `{version}`, expected {LEAN_TOOLCHAIN}",
            lean.display()
        );
        Ok(Self {
            bin,
            version,
            lake_cache: None,
        })
    }

    fn path_env(&self) -> Result<OsString> {
        let mut paths = vec![self.bin.clone()];
        if let Some(p) = std::env::var_os("PATH") {
            paths.extend(std::env::split_paths(&p));
        }
        Ok(std::env::join_paths(paths)?)
    }

    /// Whether `module` ships prebuilt with the toolchain (`Init`, `Std`, `Lean`, ...). Such
    /// modules are always importable, and `lake build` rejects them as targets.
    pub fn ships_module(&self, module: &str) -> bool {
        toolchain_has_module(&self.lib(), module)
    }

    /// The toolchain's own library: `Init`, `Std`, `Lean` and the rest, compiled.
    fn lib(&self) -> PathBuf {
        self.bin.join("../lib/lean")
    }

    /// `lake` in `project`, as this tool runs it. Where Lake's artifact cache is on, Lake keeps
    /// what it builds in the cache, and names it there, unless it is told to restore the files
    /// to the build directory, which is where the Challenge's and the proof file's own module
    /// have to be ([`built_as_its_module`]). `LAKE_RESTORE_ARTIFACTS` tells it so; a lakefile
    /// that sets `restoreAllArtifacts` itself is not overridden.
    ///
    /// After [`Toolchain::compile_from_source`], Lake is also kept from every way of getting
    /// a compiled file without compiling it: it downloads no prebuilt archive of a package
    /// (`LAKE_NO_CACHE`), and takes no module from its artifact cache, which is off
    /// (`LAKE_ARTIFACT_CACHE`) and, for a package whose lakefile turns it on by itself,
    /// empty (`LAKE_CACHE_DIR`).
    fn lake(&self, project: &Path) -> Result<Command> {
        let mut lake = Command::new(self.bin.join("lake"));
        lake.current_dir(project)
            .env("PATH", self.path_env()?)
            .env("LAKE_RESTORE_ARTIFACTS", "true");
        if let Some(cache) = &self.lake_cache {
            lake.env("LAKE_NO_CACHE", "true")
                .env("LAKE_ARTIFACT_CACHE", "false")
                .env("LAKE_CACHE_DIR", cache.path());
        }
        Ok(lake)
    }

    /// Have Lake compile the packages `names` of the workspace from their sources in this
    /// run: what is compiled of them is removed (`lake clean`, which removes a package's
    /// build directory), and from here on Lake is run so that it compiles what a build needs
    /// of them, and gets it from nowhere else ([`Toolchain::lake`]). The compiled files there
    /// were for these packages, however they came to be there, are then not used.
    pub fn compile_from_source(&mut self, project: &Path, names: &[String]) -> Result<()> {
        if names.is_empty() {
            return Ok(());
        }
        if let Some(odd) = names.iter().find(|n| n.is_empty() || n.starts_with('-')) {
            bail!("--from-source: `{odd}` is no name of a package");
        }
        self.lake_cache = Some(
            tempfile::Builder::new()
                .prefix("pico-lean-lake-")
                .tempdir()?,
        );
        let res = self
            .lake(project)?
            .arg("clean")
            .args(names)
            .output()
            .context("cannot run lake")?;
        ensure!(
            res.status.success(),
            "--from-source: `lake clean {}` failed: {}",
            names.join(" "),
            String::from_utf8_lossy(&res.stderr).trim()
        );
        eprintln!(
            "compiling from source: {} (what was compiled of {} is removed)",
            names.join(", "),
            if names.len() == 1 { "it" } else { "them" }
        );
        Ok(())
    }

    /// `lake build` of `file` and of the modules `more`, output into `log`; then the
    /// requirement that Lake built `file` as its module of this project, and Lake's list of
    /// the compiled files it uses for what was built and for every module that it imports,
    /// directly or not. The list is all that an export of `file` or of a module of `more` is
    /// shown ([`ModuleDir`]). The file named on the command line is then the source of what
    /// is exported, and each module it imports is the one Lake compiled it against: no target
    /// of the same name stands in for the file, and no compiled file that merely has a
    /// module's name stands in for a module. The workspace the build was made in is held to
    /// its sources as well: no entry of a library directory stands in front of the
    /// toolchain's library ([`Toolchain::refuse_toolchain_entries`]), and the git
    /// dependencies are their repositories at the pinned commits ([`check_dependencies`]).
    ///
    /// An error quotes the log's tail only if `show_tail`: the log of a private build can
    /// contain private source. With the tail the build is the Challenge's or a public
    /// module's, without it the proof's: the kind of the error when Lean refuses the build.
    pub fn build(
        &self,
        project: &Path,
        file: &ProjectFile,
        more: &[String],
        log: &Path,
        show_tail: bool,
    ) -> Result<Named> {
        let roots = root_names(&self.lib())?;
        let mut targets = vec![file.target()];
        targets.extend(more.iter().map(|m| LakeTarget::module(m)));
        let command = format!(
            "lake build {}",
            targets
                .iter()
                .map(LakeTarget::to_string)
                .collect::<Vec<_>>()
                .join(" ")
        );
        let log_file = File::create(log)?;
        let status = self
            .lake(project)?
            .arg("build")
            .args(targets.iter().map(LakeTarget::to_string))
            .stdout(log_file.try_clone()?)
            .stderr(log_file)
            .status()
            .context("cannot run lake")?;
        if !status.success() {
            let text = std::fs::read_to_string(log).unwrap_or_default();
            // Lake found no module for the path, and built nothing.
            if no_module_has_the_source(&text) {
                return Err(Kind::NotItsModule.of(anyhow!(
                    "`{file}` is a module of no library of this project: Lake has no target \
                     for the file (`{command}`; Lake's output is in {})",
                    log.display()
                )));
            }
            // What stands in front of the toolchain's library is the reason, where Lean's own
            // words are only that a module of the toolchain is not there.
            if let Err(e) = self.refuse_toolchain_entries(project, &roots) {
                if crate::advice::kind_of(&e) == Kind::ToolchainName {
                    return Err(e);
                }
            }
            let kind = if show_tail {
                Kind::PublicBuild
            } else {
                Kind::ProofBuild
            };
            return Err(kind.of(lake_failed(&command, log, &text, show_tail)));
        }
        // After the build: Lake has fetched the dependencies by then, at the manifest's
        // revisions, and can itself have put files into a library directory, where it unpacks
        // a prebuilt archive of a package. The workspace is looked at beside the question
        // to Lake.
        let (entries, dependencies, built) = std::thread::scope(|scope| {
            let entries = scope.spawn(|| self.refuse_toolchain_entries(project, &roots));
            let dependencies = scope.spawn(|| check_dependencies(project));
            let built = self.ask_what_was_built(project, file, more, &targets, log, show_tail);
            (entries.join().unwrap(), dependencies.join().unwrap(), built)
        });
        entries?;
        dependencies?;
        let built = built?;
        let named = self
            .name_what_is_read(project, &built)
            .and_then(|named| refuse_toolchain_modules(&named, &roots).map(|()| named));
        match named {
            Err(e) if !show_tail => Err(in_the_log(e, &format!("`{file}`"), log)),
            named => named,
        }
    }

    /// Ask Lake, after the build, what it made of the source `file` and of each module of
    /// `more`, and what it has each of them import (`lake query`), and require the `.olean`
    /// it makes of `file` to be the file's module of this project.
    fn ask_what_was_built(
        &self,
        project: &Path,
        file: &ProjectFile,
        more: &[String],
        targets: &[LakeTarget],
        log: &Path,
        show_tail: bool,
    ) -> Result<Vec<Built>> {
        let specs: Vec<String> = targets
            .iter()
            .flat_map(|target| [format!("{target}:olean"), format!("{target}:setup")])
            .collect();
        let res = self
            .lake(project)?
            .args(["query", "--json"])
            .args(&specs)
            .output()
            .context("cannot run lake")?;
        let query = Query {
            command: format!("lake query --json {}", specs.join(" ")),
            succeeded: res.status.success(),
            stdout: String::from_utf8_lossy(&res.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&res.stderr).into_owned(),
        };
        query.built(project, file, more, log, show_tail)
    }

    /// The compiled files an export of the modules of `built` reads, as Lake names them:
    /// each module's own, and those of every module it imports, directly or not.
    ///
    /// For a module that is not of the module system, that is what Lake's setup of it
    /// lists. The setup of a module of the module system lists what its elaboration reads,
    /// which is less than an export reads: not the private part of a module, and not what is
    /// imported privately. Where a module of `built` is one, Lake is asked instead what it
    /// gives a file that imports them all and is no module of the module system itself
    /// (`lake setup-file`): every module of their closure, with all its parts.
    fn name_what_is_read(&self, project: &Path, built: &[Built]) -> Result<Named> {
        if built.iter().all(|b| !b.setup.is_module) {
            return named_by_setups(project, built);
        }
        // A file of no library, with no `module` header: it need not stay, Lake reads it now.
        let scratch = tempfile::Builder::new().prefix("pico-lean-").tempdir()?;
        let importer = scratch.path().join("Importer.lean");
        let imports: String = built
            .iter()
            .map(|b| format!("import {}\n", b.module))
            .collect();
        std::fs::write(&importer, imports)?;
        let res = self
            .lake(project)?
            .arg("setup-file")
            .arg(&importer)
            .output()
            .context("cannot run lake")?;
        ensure!(
            res.status.success(),
            "`lake setup-file` failed for a file that imports {}: {}",
            built
                .iter()
                .map(|b| format!("`{}`", b.module))
                .collect::<Vec<_>>()
                .join(", "),
            String::from_utf8_lossy(&res.stderr).trim()
        );
        let setup: Setup = serde_json::from_slice(&res.stdout)
            .context("`lake setup-file` did not answer with a module's setup")?;
        named_by_importer(project, built, &setup)
    }

    /// Refuse an entry of a library directory of the workspace under one of `roots`, the
    /// root names of the toolchain's own library (`Init`, `Std`, `Lean`, ...).
    ///
    /// No package declares the toolchain's modules, so Lake names no file for them, and
    /// `lean` finds each by its root name: in the library directories of the workspace's
    /// packages first, when Lake compiles a module, and in the toolchain's own library last.
    /// An entry under such a name in a package's library directory is therefore read in
    /// place of the toolchain's modules. With none there once the build is done, and no
    /// module of the workspace under such a name ([`refuse_toolchain_modules`]), what Lake
    /// compiled was compiled against the toolchain's modules, which is also what an export
    /// reads them from.
    fn refuse_toolchain_entries(&self, project: &Path, roots: &BTreeSet<String>) -> Result<()> {
        for dir in self.library_dirs(project)? {
            if let Some((entry, root)) = claims_a_root(&dir, roots) {
                return Err(Kind::ToolchainName.of(anyhow!(
                    "`{}` is in a library directory of the workspace under the root name \
                     `{root}` of the toolchain's own library: Lean reads the toolchain's \
                     `{root}` modules from that directory first",
                    entry.display()
                )));
            }
        }
        Ok(())
    }

    /// The library directories of the workspace's packages, as Lake gives them to the `lean`
    /// that compiles a module (`lake env`, of whose `LEAN_PATH` they are all but the
    /// toolchain's own library): where `lean` looks for a module that Lake names no file for.
    fn library_dirs(&self, project: &Path) -> Result<Vec<PathBuf>> {
        let res = self
            .lake(project)?
            .arg("env")
            .env_remove("LEAN_PATH")
            .output()
            .context("cannot run lake")?;
        ensure!(
            res.status.success(),
            "`lake env` failed: {}",
            String::from_utf8_lossy(&res.stderr).trim()
        );
        let vars = String::from_utf8_lossy(&res.stdout);
        let path = vars
            .lines()
            .find_map(|line| line.strip_prefix("LEAN_PATH="))
            .context("`lake env` names no LEAN_PATH")?;
        let own = self
            .lib()
            .canonicalize()
            .with_context(|| format!("cannot read `{}`", self.lib().display()))?;
        // A directory that is not there holds nothing.
        Ok(std::env::split_paths(path)
            .map(|dir| project.join(dir))
            .filter(|dir| dir.canonicalize().is_ok_and(|dir| dir != own))
            .collect())
    }

    /// `leanexport` or `lean`, to read the modules of `dir` and the toolchain's own and no
    /// other: `LEAN_PATH` is `dir` alone, and the toolchain's library is this toolchain's,
    /// whatever `LEAN_SYSROOT` says.
    fn reader(&self, tool: &str, project: &Path, dir: &ModuleDir) -> Result<Command> {
        let mut cmd = Command::new(self.bin.join(tool));
        cmd.current_dir(project)
            .env("PATH", self.path_env()?)
            .env("LEAN_PATH", dir.path())
            .env("LEAN_SYSROOT", self.bin.join(".."));
        Ok(cmd)
    }

    /// The modules `file` imports directly (`lean --deps`), by name: each a module of `dir`
    /// or of the toolchain. leanexport then exports their whole transitive closure.
    pub fn direct_imports(
        &self,
        project: &Path,
        dir: &ModuleDir,
        file: &Path,
    ) -> Result<Vec<String>> {
        let lib = self.lib().canonicalize()?;
        let res = self
            .reader("lean", project, dir)?
            .arg("--deps")
            .arg(file.canonicalize()?)
            .output()
            .context("cannot run lean --deps")?;
        if !res.status.success() {
            let err = String::from_utf8_lossy(&res.stderr);
            return Err(match not_named_in(&err) {
                Some(module) => not_named(&module),
                None => anyhow!("`lean --deps {}` failed: {}", file.display(), err.trim()),
            });
        }
        let mut out = Vec::new();
        for line in String::from_utf8(res.stdout)?
            .lines()
            .filter(|l| !l.trim().is_empty())
        {
            let olean = Path::new(line.trim());
            // A module of `dir` is a link there: its path is taken as `lean` printed it.
            let module = match olean.strip_prefix(dir.path()) {
                Ok(rel) => {
                    let module = module_name_of_relative(&rel.with_extension("lean"))?;
                    // `lean` gives the place of a module under a root name that is there,
                    // whether or not the module is.
                    if !olean.exists() {
                        return Err(not_named(&format!("the module `{module}`")));
                    }
                    module
                }
                Err(_) => {
                    let olean = olean
                        .canonicalize()
                        .with_context(|| format!("import `{line}` is not built"))?;
                    let rel = olean
                        .strip_prefix(&lib)
                        .with_context(|| format!("import `{line}` is outside LEAN_PATH"))?;
                    module_name_of_relative(&rel.with_extension("lean"))?
                }
            };
            out.push(module);
        }
        out.sort();
        out.dedup();
        ensure!(!out.is_empty(), "`{}` imports nothing", file.display());
        Ok(out)
    }

    /// `leanexport <modules> [-- <decls>]` into `out`, reading the modules of `dir` and the
    /// toolchain's own. Without decls the whole environment of the modules is exported.
    pub fn export(
        &self,
        project: &Path,
        dir: &ModuleDir,
        modules: &[String],
        decls: &[String],
        out: &Path,
    ) -> Result<()> {
        let file =
            File::create(out).with_context(|| format!("cannot create `{}`", out.display()))?;
        let mut cmd = self.reader("leanexport", project, dir)?;
        cmd.args(modules);
        if !decls.is_empty() {
            cmd.arg("--").args(decls);
        }
        let res = cmd
            .stdout(file)
            .stderr(Stdio::piped())
            .output()
            .context("cannot run leanexport")?;
        if !res.status.success() {
            let err = String::from_utf8_lossy(&res.stderr);
            if let Some(module) = not_named_in(&err) {
                return Err(not_named(&module));
            }
            bail!("leanexport failed: {}{}", err.trim(), map_count_hint(&err));
        }
        Ok(())
    }
}

/// The name Lake gives, in a setup, to a file that is no module of the workspace.
const NO_MODULE: &str = "_unknown";

/// What an export of the modules of `built` reads, none of them a module of the module
/// system: each module's own `.olean`, and what Lake's setup of it lists.
fn named_by_setups(project: &Path, built: &[Built]) -> Result<Named> {
    let mut named = Named::default();
    for b in built {
        named.add(&b.module, &[vec![project.join(&b.olean)]])?;
        for (module, files) in &b.setup.import_arts {
            named.add(module, &within(project, files))?;
        }
    }
    Ok(named)
}

/// What an export of the modules of `built` reads, by `importer`: Lake's setup of a file that
/// imports them all, is no module of the workspace, and is none of the module system. Lake
/// finds a module to import by its name, so each has to be the module that was built.
fn named_by_importer(project: &Path, built: &[Built], importer: &Setup) -> Result<Named> {
    ensure!(
        importer.name == NO_MODULE && !importer.is_module,
        "`lake setup-file` took the file it was given for the module `{}` of the workspace",
        importer.name
    );
    let mut named = Named::default();
    for (module, files) in &importer.import_arts {
        named.add(module, &within(project, files))?;
    }
    for b in built {
        let imported = named.olean(&b.module);
        let same = imported.is_some_and(|imported| {
            match (
                imported.canonicalize(),
                project.join(&b.olean).canonicalize(),
            ) {
                (Ok(imported), Ok(built)) => imported == built,
                _ => false,
            }
        });
        ensure!(
            same,
            "Lake builds the module `{}` to `{}`, and has a file that imports it read {}",
            b.module,
            b.olean.display(),
            imported.map_or("no file for it".to_string(), |o| format!(
                "`{}`",
                o.display()
            ))
        );
    }
    Ok(named)
}

/// The files of Lake's list `files`, each as a path that does not depend on the directory a
/// command runs in: Lake names them in full, and one that it did not is the project's.
fn within(project: &Path, files: &[Vec<PathBuf>]) -> Vec<Vec<PathBuf>> {
    files
        .iter()
        .map(|parts| parts.iter().map(|file| project.join(file)).collect())
        .collect()
}

/// The root names of the library in `lib`: of its module `A.B.C` the name `A`, which is how
/// Lean finds the directory a module is read from.
fn root_names(lib: &Path) -> Result<BTreeSet<String>> {
    let mut roots = BTreeSet::new();
    let entries =
        std::fs::read_dir(lib).with_context(|| format!("cannot read `{}`", lib.display()))?;
    for entry in entries {
        let entry = entry.with_context(|| format!("cannot read `{}`", lib.display()))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if entry.path().is_dir() {
            roots.insert(name);
        } else if let Some(root) = name.strip_suffix(".olean") {
            roots.insert(root.to_string());
        }
    }
    Ok(roots)
}

/// The entry of `dir` by which Lean would take `dir` for the place of a root name of
/// `roots`, with that name: a directory, or anything else, of the root's name, or its
/// `.olean`. Asked of the file system, which decides whether the case of a name counts.
fn claims_a_root<'a>(dir: &Path, roots: &'a BTreeSet<String>) -> Option<(PathBuf, &'a str)> {
    roots.iter().find_map(|root| {
        [dir.join(root), dir.join(format!("{root}.olean"))]
            .into_iter()
            .find(|entry| entry.symlink_metadata().is_ok())
            .map(|entry| (entry, root.as_str()))
    })
}

/// Refuse a module of `named` under one of `roots`, the root names of the toolchain's own
/// library: Lake builds it into a library directory of the workspace, where it stands in
/// front of the toolchain's modules of that name ([`Toolchain::refuse_toolchain_entries`]).
fn refuse_toolchain_modules(named: &Named, roots: &BTreeSet<String>) -> Result<()> {
    for module in named.modules() {
        let root = module_rel_path(module)
            .and_then(|rel| Some(rel.iter().next()?.to_str()?.to_string()))
            .unwrap_or_default();
        if roots.contains(&root) {
            return Err(Kind::ToolchainName.of(anyhow!(
                "the workspace has a module `{module}` of its own (Lake builds it to `{}`), \
                 under the root name `{root}` of the toolchain's own library",
                named.olean(module).unwrap_or(Path::new("")).display()
            )));
        }
    }
    Ok(())
}

/// What `lean` or `leanexport` did not find among the modules it was shown, from the words
/// of its error: a module, or a root name under which it was shown none.
fn not_named_in(error: &str) -> Option<String> {
    for line in error.lines() {
        if let Some(rest) = line.split_once("unknown module prefix '") {
            let root = rest.1.split('\'').next()?;
            return Some(format!("a module under the name `{root}`"));
        }
        if let Some((_, rest)) = line.split_once("' of module ") {
            if let Some(module) = rest.strip_suffix(" does not exist") {
                return Some(format!("the module `{module}`"));
            }
        }
    }
    None
}

/// The refusal of an export that needs `module` (a module, or one under a root name, as
/// [`not_named_in`] words it), for which Lake names no file.
fn not_named(module: &str) -> anyhow::Error {
    Kind::UndeclaredModule.of(anyhow!(
        "{module} is imported, and Lake names no compiled file for it: no package of the \
         workspace declares such a module. A compiled file that merely has the name, in a \
         build directory of the workspace, is not read"
    ))
}

/// `e`, an error about what `of` (a file, in a message's words) reads, for a build whose
/// details stay off the terminal: they go to `log`, and the error that is returned names the
/// log and keeps the kind.
fn in_the_log(e: anyhow::Error, of: &str, log: &Path) -> anyhow::Error {
    let kind = crate::advice::kind_of(&e);
    let said = match std::fs::write(log, format!("{e:#}\n")) {
        Ok(()) => anyhow!(
            "the compiled modules that {of} reads are not as Lake names them; details in {} \
             (private: they can name a module of your proof)",
            log.display()
        ),
        Err(w) => anyhow!(
            "the compiled modules that {of} reads are not as Lake names them, and the \
             details could not be written to {}: {w}",
            log.display()
        ),
    };
    kind.of(said)
}

#[derive(Deserialize)]
struct Manifest {
    #[serde(rename = "packagesDir", default)]
    packages_dir: Option<String>,
    #[serde(default)]
    packages: Vec<ManifestPackage>,
}

#[derive(Deserialize)]
struct ManifestPackage {
    name: String,
    #[serde(rename = "type")]
    kind: String,
    #[serde(default)]
    rev: Option<String>,
}

/// A git dependency as `lake-manifest.json` lists it.
#[derive(Debug, PartialEq, Eq)]
struct GitDependency {
    name: String,
    /// The checkout of its repository. A package in a subdirectory of its repository is in
    /// a directory of the checkout.
    checkout: PathBuf,
    /// The commit the manifest pins.
    rev: Option<String>,
}

/// The project's git dependencies, as `lake-manifest.json` lists them. A `path` dependency
/// is a directory of the user's own: no commit pins its content.
fn git_dependencies(project: &Path) -> Result<Vec<GitDependency>> {
    let path = project.join("lake-manifest.json");
    if !path.is_file() {
        return Ok(vec![]);
    }
    parse_manifest(project, &std::fs::read_to_string(&path)?)
}

fn parse_manifest(project: &Path, text: &str) -> Result<Vec<GitDependency>> {
    let m: Manifest = serde_json::from_str(text).context("lake-manifest.json")?;
    let pkgs = project.join(m.packages_dir.as_deref().unwrap_or(".lake/packages"));
    Ok(m.packages
        .into_iter()
        .filter(|p| p.kind != "path")
        .map(|p| GitDependency {
            checkout: pkgs.join(&p.name),
            name: p.name,
            rev: p.rev,
        })
        .collect())
}

/// Hold the project's git dependencies to their repositories: refuse one whose repository
/// carries compiled files, and one whose checkout is not what the repository has at the
/// revision the manifest pins. A `path` dependency is a directory of the user's own, and is
/// taken as it is.
fn check_dependencies(project: &Path) -> Result<()> {
    let deps = git_dependencies(project)?;
    // A workspace over Mathlib has a dozen of them: each is asked on a thread of its own,
    // and the first that is refused, in the manifest's order, is the one that is named.
    let checked: Vec<Result<()>> = std::thread::scope(|scope| {
        let asked: Vec<_> = deps
            .iter()
            .map(|dep| {
                scope.spawn(move || {
                    require_own_repository(&dep.name, &dep.checkout)?;
                    refuse_tracked_compiled_files(&dep.name, &dep.checkout)?;
                    refuse_local_changes(&dep.name, &dep.checkout, dep.rev.as_deref())
                })
            })
            .collect();
        asked.into_iter().map(|job| job.join().unwrap()).collect()
    });
    checked.into_iter().collect()
}

/// The standard output of `git <args>` in `dir`, for the repository that `dir` is in: no
/// variable of the environment names another.
fn git(dir: &Path, args: &[&str]) -> Result<Vec<u8>> {
    let mut git = Command::new("git");
    git.arg("-C").arg(dir).arg("--no-optional-locks").args(args);
    for variable in [
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_COMMON_DIR",
    ] {
        git.env_remove(variable);
    }
    let out = git.output().context("cannot run `git`")?;
    ensure!(
        out.status.success(),
        "`git {}` failed in `{}`: {}",
        args.join(" "),
        dir.display(),
        String::from_utf8_lossy(&out.stderr).trim()
    );
    Ok(out.stdout)
}

/// The paths of a NUL-separated list that git printed.
fn git_paths(list: &[u8]) -> Vec<String> {
    list.split(|b| *b == 0)
        .filter(|path| !path.is_empty())
        .map(|path| String::from_utf8_lossy(path).into_owned())
        .collect()
}

/// `first` and how many more there are, as a refusal names the files it is about.
fn first_of(files: &[String]) -> String {
    match files {
        [] => String::new(),
        [only] => format!("`{only}`"),
        [first, rest @ ..] => format!("`{first}` and {} more", rest.len()),
    }
}

/// Require `checkout`, where the manifest has the git dependency `name`, to be the top of a
/// git repository: what git says there is then said of the dependency, and not of a
/// repository the directory happens to be inside.
fn require_own_repository(name: &str, checkout: &Path) -> Result<()> {
    let is_its_top = git(checkout, &["rev-parse", "--show-toplevel"])
        .ok()
        .map(|top| PathBuf::from(String::from_utf8_lossy(&top).trim_end_matches(['\r', '\n'])))
        .is_some_and(|top| match (top.canonicalize(), checkout.canonicalize()) {
            (Ok(top), Ok(checkout)) => top == checkout,
            _ => false,
        });
    ensure!(
        is_its_top,
        "the dependency `{name}` is a git dependency in `lake-manifest.json`, and `{}` is not \
         the checkout of a git repository: remove the directory, and Lake fetches the \
         dependency again",
        checkout.display()
    );
    Ok(())
}

/// What a repository must not track: the directory Lake builds into, at any depth, and a
/// compiled module anywhere. Whatever the case of the letters: a file system that ignores it
/// puts `.LAKE` where `.lake` is.
const COMPILED_FILES: [&str; 4] = [
    ":(glob,icase)**/.lake",
    ":(glob,icase)**/.lake/**",
    ":(glob,icase)**/*.olean",
    ":(glob,icase)**/*.olean.*",
];

/// Refuse the git dependency `name`, checked out in `checkout`, if its repository carries
/// compiled files. Lake takes a compiled module that it finds in a package's build directory
/// with a matching record of its build for what the package's sources compile to, and
/// compiles nothing; a repository that tracks such files puts them there with the checkout.
fn refuse_tracked_compiled_files(name: &str, checkout: &Path) -> Result<()> {
    let mut args = vec!["ls-files", "-z", "--"];
    args.extend(COMPILED_FILES);
    let tracked = git_paths(&git(checkout, &args)?);
    if tracked.is_empty() {
        return Ok(());
    }
    Err(Kind::CompiledInRepository.of(anyhow!(
        "the dependency `{name}` carries compiled files in its repository: it tracks {} (in \
         `{}`). Files that come with a repository are not what Lake compiled from the \
         dependency's sources, and Lake would use them as if they were",
        first_of(&tracked),
        checkout.display()
    )))
}

/// Refuse the git dependency `name` if its checkout is not what its repository has at `rev`,
/// the commit the manifest pins: it is at another commit, a file the repository tracks is
/// changed, or a file is there that the repository neither tracks nor ignores. Lake builds
/// a checkout as it finds it, so the sources that are compiled would not be the pinned ones.
fn refuse_local_changes(name: &str, checkout: &Path, rev: Option<&str>) -> Result<()> {
    let head = git(checkout, &["rev-parse", "HEAD"])?;
    let head = String::from_utf8_lossy(&head).trim().to_string();
    if let Some(rev) = rev.filter(|rev| *rev != head) {
        return Err(Kind::DependencyChanged.of(anyhow!(
            "the dependency `{name}` is checked out at `{head}`, and `lake-manifest.json` pins \
             `{rev}` (in `{}`)",
            checkout.display()
        )));
    }
    let status = git(checkout, &["status", "--porcelain=v1", "-z"])?;
    let changed = changed_files(&status);
    if changed.is_empty() {
        return Ok(());
    }
    Err(Kind::DependencyChanged.of(anyhow!(
        "the dependency `{name}` has local changes: {} (in `{}`). Lake builds the checkout as \
         it is, and the manifest pins what the repository has at `{head}`",
        first_of(&changed),
        checkout.display()
    )))
}

/// The files that `git status --porcelain=v1 -z` lists: changed, added, removed, or neither
/// tracked nor ignored. Not among them is what is under a directory `.lake`: Lake's own
/// output, which a repository without a `.gitignore` shows as untracked.
fn changed_files(status: &[u8]) -> Vec<String> {
    let mut files = Vec::new();
    let mut entries = status.split(|b| *b == 0).filter(|e| !e.is_empty());
    while let Some(entry) = entries.next() {
        // `XY <path>`, and after a rename or a copy the path it was made from, as an entry
        // of its own.
        let (state, path) = entry.split_at(entry.len().min(3));
        if state.iter().take(2).any(|s| matches!(s, b'R' | b'C')) {
            entries.next();
        }
        let path = String::from_utf8_lossy(path).into_owned();
        if !Path::new(&path)
            .components()
            .any(|c| c.as_os_str() == ".lake")
        {
            files.push(path);
        }
    }
    files
}

/// The error of a `lake` command that failed, its output `text` being in `log`. The tail of
/// the output is quoted only if `show_tail`.
fn lake_failed(command: &str, log: &Path, text: &str, show_tail: bool) -> anyhow::Error {
    if !show_tail {
        return anyhow!(
            "`{command}` failed; details in {} (private: it can quote your source)",
            log.display()
        );
    }
    let tail: Vec<&str> = text.lines().rev().take(20).collect();
    let tail: Vec<&str> = tail.into_iter().rev().collect();
    anyhow!(
        "`{command}` failed (full log: {}):\n{}",
        log.display(),
        tail.join("\n")
    )
}

/// What Lake answers about one target of a build: the file a command names, or a
/// `--public-module`.
#[derive(Debug)]
struct Built {
    /// The module's name.
    module: String,
    /// The `.olean` Lake makes of it.
    olean: PathBuf,
    /// What Lake has it import.
    setup: Setup,
}

/// Of the setup Lake hands the `lean` that compiles a module: the module's name, whether it
/// is a module of the module system, and the compiled files of every module that Lake has it
/// import, directly or not. Each module's files are in the order of [`ARTIFACT_SUFFIXES`].
/// `lake query --json <target>:setup` answers with it, and `lake setup-file` prints it.
#[derive(Debug, Deserialize)]
struct Setup {
    name: String,
    #[serde(rename = "isModule")]
    is_module: bool,
    #[serde(rename = "importArts")]
    import_arts: BTreeMap<String, Vec<Vec<PathBuf>>>,
}

/// A `lake query --json` for the `.olean` and the setup of each of its targets, that has
/// run: the command as an error names it, and what Lake did.
struct Query {
    command: String,
    succeeded: bool,
    stdout: String,
    stderr: String,
}

impl Query {
    /// Lake's answers for `file` and for each module of `more`, in that order, with the
    /// requirement that the `.olean` Lake makes of `file` is the file's module of this
    /// project. Lake's own output goes where the build's went, into `log`: it can quote the
    /// source, and reaches the terminal only if `show_tail`.
    fn built(
        &self,
        project: &Path,
        file: &ProjectFile,
        more: &[String],
        log: &Path,
        show_tail: bool,
    ) -> Result<Vec<Built>> {
        if !self.succeeded {
            // The build before it succeeded, so this is a build that fails now: the file
            // changed in between, or Lake could not write.
            std::fs::write(log, &self.stderr)?;
            let kind = if show_tail {
                Kind::PublicBuild
            } else {
                Kind::ProofBuild
            };
            return Err(kind.of(lake_failed(&self.command, log, &self.stderr, show_tail)));
        }
        let modules: Vec<&str> = std::iter::once(file.module.as_str())
            .chain(more.iter().map(String::as_str))
            .collect();
        let built = match lake_answers(&self.stdout, &modules) {
            Ok(built) => built,
            Err(e) if show_tail => return Err(e),
            Err(_) => {
                std::fs::write(log, format!("{}{}", self.stdout, self.stderr))?;
                bail!(
                    "`{}` did not answer with a path and a setup for each target; its output \
                     is in {} (private: it can quote your source)",
                    self.command,
                    log.display()
                );
            }
        };
        built_as_its_module(project, file, &built[0].olean).refused_as(Kind::NotItsModule)?;
        Ok(built)
    }
}

/// Whether the output of a refused `lake build ./<path>` ends with Lake's words for a path
/// that is the source of no module of the workspace. Lake then reads `./A.lean` as the target
/// `A.lean` of a package `.`, and has no reading of a longer path.
fn no_module_has_the_source(output: &str) -> bool {
    let error = output
        .lines()
        .rev()
        .find_map(|line| line.strip_prefix("error: "));
    error.is_some_and(|e| {
        e == "unknown package `.`" || e.starts_with("unknown module source path `")
    })
}

/// Lake's answers to a `lake query --json` for the `.olean` and the setup of each of
/// `modules`, in their order: for each a JSON string, the path of the `.olean` Lake makes of
/// the module, and then the setup, a JSON object.
fn lake_answers(answer: &str, modules: &[&str]) -> Result<Vec<Built>> {
    let shown = || {
        let cut: String = answer.trim().chars().take(200).collect();
        format!("`lake query` answered `{cut}`, not a path and a setup for each target")
    };
    let mut values = serde_json::Deserializer::from_str(answer).into_iter::<serde_json::Value>();
    let mut next =
        || -> Result<serde_json::Value> { values.next().with_context(shown)?.with_context(shown) };
    let mut built = Vec::new();
    for module in modules {
        let olean: String = serde_json::from_value(next()?).with_context(shown)?;
        ensure!(
            !olean.is_empty(),
            "`lake query` answered with an empty path"
        );
        let setup: Setup = serde_json::from_value(next()?).with_context(shown)?;
        built.push(Built {
            module: module.to_string(),
            olean: PathBuf::from(olean),
            setup,
        });
    }
    ensure!(values.next().is_none(), shown());
    Ok(built)
}

/// Require that `built`, the `.olean` Lake makes of the source `file`, is in the place of
/// the module name `file` stands for, in this project's own library directory.
fn built_as_its_module(project: &Path, file: &ProjectFile, built: &Path) -> Result<()> {
    let read = file.olean(project)?;
    let same = match (built.canonicalize(), read.canonicalize()) {
        (Ok(built), Ok(read)) => built == read,
        (Err(e), _) => {
            return Err(e).with_context(|| {
                format!(
                    "Lake names `{}` as what it builds `{file}` to, and that file cannot be \
                     read",
                    built.display()
                )
            })
        }
        // The module's place in this project's library directory is empty.
        (Ok(_), Err(_)) => false,
    };
    ensure!(
        same,
        "Lake does not build `{file}` as the module `{}` of this project: it builds the file \
         to `{}`, and the module's place is `{}`",
        file.module,
        built.display(),
        read.display()
    );
    Ok(())
}

/// The project's own library directory.
fn own_lib(project: &Path) -> PathBuf {
    project.join(".lake/build/lib/lean")
}

/// Every imported module costs leanexport several memory maps; on Linux a Mathlib-sized import
/// exceeds the default `vm.max_map_count` (65530) and file reads fail with ENOMEM.
fn map_count_hint(err: &str) -> String {
    let limit = std::fs::read_to_string("/proc/sys/vm/max_map_count").ok();
    match limit.and_then(|l| l.trim().parse::<u64>().ok()) {
        Some(n) if err.contains("failed to read file") && n < 1 << 20 => format!(
            "\nhint: this is usually the per-process memory-map limit (vm.max_map_count = {n}); \
             raise it, e.g. `sudo sysctl -w vm.max_map_count=1048576`"
        ),
        _ => String::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn toolchain_pin() {
        check_toolchain_pin("leanprover/lean4:v4.36.0\n").unwrap();
        for bad in [
            "leanprover/lean4:v4.38.0",
            "leanprover/lean4:v4.36.0-rc1",
            "stable",
            "",
        ] {
            let e = check_toolchain_pin(bad).unwrap_err().to_string();
            assert!(e.contains("supports only"), "{bad}: {e}");
        }
    }

    #[test]
    fn module_names() {
        let m = |s: &str| module_name_of_relative(Path::new(s));
        assert_eq!(m("MyProof.lean").unwrap(), "MyProof");
        assert_eq!(m("Foo/Bar/Baz.lean").unwrap(), "Foo.Bar.Baz");
        assert_eq!(
            m("Challenge/12.34/5.lean").unwrap(),
            "Challenge.«12.34».«5»"
        );
        assert!(m("Foo.txt").is_err());
        assert!(m("../Foo.lean").is_err());
        assert_eq!(m("a.b/C.lean").unwrap(), "«a.b».C");
        assert!(m("a»/C.lean").is_err());
    }

    #[test]
    fn module_rel_paths() {
        let p = |s: &str| module_rel_path(s);
        assert_eq!(p("Foo.Bar"), Some(PathBuf::from("Foo/Bar")));
        assert_eq!(
            p("Challenge.«12.34».«5»"),
            Some(PathBuf::from("Challenge/12.34/5"))
        );
        assert_eq!(p("«a.b».C"), Some(PathBuf::from("a.b/C")));
        for bad in ["", "A..B", "A.", "«A", "../x", "a/b", "«..».x"] {
            assert_eq!(p(bad), None, "{bad}");
        }
    }

    #[test]
    fn module_name_needs_file_inside_project() {
        let dir = tempfile::tempdir().unwrap();
        let proj = dir.path().join("p");
        std::fs::create_dir_all(proj.join("Sub")).unwrap();
        std::fs::write(proj.join("lakefile.toml"), "").unwrap();
        std::fs::write(proj.join("Sub/X.lean"), "").unwrap();
        std::fs::write(dir.path().join("Out.lean"), "").unwrap();
        let proj = find_project(&proj.join("Sub/X.lean"), None).unwrap();
        let file = ProjectFile::new(&proj, &proj.join("Sub/X.lean")).unwrap();
        assert_eq!(file.module, "Sub.X");
        assert_eq!(file.to_string(), "Sub/X.lean");
        assert!(ProjectFile::new(&proj, &dir.path().join("Out.lean")).is_err());
    }

    fn project_file(rel: &str) -> ProjectFile {
        ProjectFile {
            rel: PathBuf::from(rel),
            module: module_name_of_relative(Path::new(rel)).unwrap(),
        }
    }

    #[test]
    fn lake_targets_are_no_bare_names() {
        // A file is a path, whatever its first character is; a module is marked as one.
        for (rel, target) in [
            ("Challenge.lean", "./Challenge.lean"),
            ("My/Challenge.lean", "./My/Challenge.lean"),
            ("+Odd.lean", "./+Odd.lean"),
            ("@odd/-Name.lean", "./@odd/-Name.lean"),
        ] {
            assert_eq!(project_file(rel).target().to_string(), target);
        }
        assert_eq!(LakeTarget::module("Challenge").to_string(), "+Challenge");
        assert_eq!(LakeTarget::module("Lib.«a.b»").to_string(), "+Lib.«a.b»");
    }

    #[test]
    fn the_olean_of_a_project_file_is_its_place_in_the_projects_library() {
        let p = Path::new("/proj");
        let olean = |rel: &str| project_file(rel).olean(p).unwrap();
        assert_eq!(
            olean("Challenge.lean"),
            Path::new("/proj/.lake/build/lib/lean/Challenge.olean")
        );
        assert_eq!(
            olean("My/Challenge.lean"),
            Path::new("/proj/.lake/build/lib/lean/My/Challenge.olean")
        );
        // The last part of a dotted name is kept.
        assert_eq!(
            olean("Challenge/12.34/5.6.lean"),
            Path::new("/proj/.lake/build/lib/lean/Challenge/12.34/5.6.olean")
        );
    }

    /// Lake's answer for a target's setup: one line of JSON.
    fn setup_json(name: &str, is_module: bool, imports: &[(&str, &[&[&str]])]) -> String {
        let arts: serde_json::Map<String, serde_json::Value> = imports
            .iter()
            .map(|(module, files)| (module.to_string(), serde_json::json!(files)))
            .collect();
        serde_json::json!({
            "dynlibs": [], "importArts": arts, "isModule": is_module, "name": name,
            "options": {}, "package": "proj", "plugins": [],
        })
        .to_string()
    }

    #[test]
    fn lake_answers_a_query_with_a_path_and_a_setup_for_each_target() {
        let dep = "/p/.lake/packages/library/.lake/build/lib/lean";
        let setup = setup_json(
            "My.Challenge",
            false,
            &[
                ("Lib.Defs", &[&[&format!("{dep}/Lib/Defs.olean")]]),
                (
                    "Lib.Mod",
                    &[
                        &[
                            &format!("{dep}/Lib/Mod.olean"),
                            &format!("{dep}/Lib/Mod.olean.server"),
                            &format!("{dep}/Lib/Mod.olean.private"),
                        ],
                        &[
                            &format!("{dep}/Lib/Mod.ir.sig"),
                            &format!("{dep}/Lib/Mod.ir"),
                        ],
                    ],
                ),
            ],
        );
        let answer = format!(
            "\"/p/.lake/build/lib/lean/My/Challenge.olean\"\n{setup}\n\"{dep}/Extra.olean\"\n{}\n",
            setup_json("Extra", true, &[])
        );
        let built = lake_answers(&answer, &["My.Challenge", "Extra"]).unwrap();
        assert_eq!(built.len(), 2);
        assert_eq!(built[0].module, "My.Challenge");
        assert_eq!(
            built[0].olean,
            Path::new("/p/.lake/build/lib/lean/My/Challenge.olean")
        );
        assert!(!built[0].setup.is_module);
        assert_eq!(built[0].setup.import_arts.len(), 2);
        assert_eq!(
            built[0].setup.import_arts["Lib.Mod"][1],
            [
                PathBuf::from(format!("{dep}/Lib/Mod.ir.sig")),
                PathBuf::from(format!("{dep}/Lib/Mod.ir"))
            ]
        );
        assert_eq!(built[1].olean, Path::new(&format!("{dep}/Extra.olean")));
        assert!(built[1].setup.is_module && built[1].setup.import_arts.is_empty());
        // A path is read as JSON writes it.
        let odd = format!(
            "\"/p/a \\\"b\\\"/\\u00e9.olean\" {}",
            setup_json("C", false, &[])
        );
        assert_eq!(
            lake_answers(&odd, &["C"]).unwrap()[0].olean,
            Path::new("/p/a \"b\"/é.olean")
        );
        let one = format!("\"/p/C.olean\"\n{}\n", setup_json("C", false, &[]));
        lake_answers(&one, &["C"]).unwrap();
        for bad in [
            String::new(),
            "\"/p/C.olean\"\n".to_string(),
            format!("\"\"\n{}\n", setup_json("C", false, &[])),
            format!("/p/C.olean\n{}\n", setup_json("C", false, &[])),
            format!("null\n{}\n", setup_json("C", false, &[])),
            format!("[\"/p/C.olean\"]\n{}\n", setup_json("C", false, &[])),
            "\"/p/C.olean\"\n{\"name\":\"C\"}\n".to_string(),
            "\"/p/C.olean\"\n\"/p/D.olean\"\n".to_string(),
            // An answer more, or a word after the last, than there are targets.
            format!("{one}{one}"),
            format!("{one} trailing"),
        ] {
            assert!(lake_answers(&bad, &["C"]).is_err(), "{bad}");
        }
        // And an answer short of the targets.
        assert!(lake_answers(&one, &["C", "D"]).is_err());
    }

    #[test]
    fn a_path_that_is_no_modules_source_is_told_from_a_failed_build() {
        // Lake's words for `./Stray.lean` and for a longer path, after its other lines.
        for output in [
            "error: unknown package `.`\n",
            "info: myproject: no previous manifest, creating one from scratch\n\
             error: unknown module source path `./X/Stray.lean`\n",
        ] {
            assert!(no_module_has_the_source(output), "{output}");
        }
        // A build Lean refused, a module Lake does not know, and no error at all.
        for output in [
            "error: Challenge.lean:2:4: unknown package `.`\nerror: build failed\n",
            "error: unknown module `Extra`\n",
            "error: unknown package `dev`\n",
            "error: unknown target `Stray.lean`\n",
            "Build completed successfully (3 jobs).\n",
            "",
        ] {
            assert!(!no_module_has_the_source(output), "{output}");
        }
    }

    #[test]
    fn only_the_projects_own_module_passes_for_the_file() {
        let dir = tempfile::tempdir().unwrap();
        let proj = dir.path().canonicalize().unwrap().join("p");
        let dep = proj.join("deps/dev");
        let lib = own_lib(&proj);
        std::fs::create_dir_all(lib.join("My")).unwrap();
        std::fs::create_dir_all(own_lib(&dep).join("My")).unwrap();
        std::fs::write(lib.join("My/Challenge.olean"), "").unwrap();
        std::fs::write(lib.join("Challenge.olean"), "").unwrap();
        std::fs::write(own_lib(&dep).join("My/Challenge.olean"), "").unwrap();
        let nested = project_file("My/Challenge.lean");
        built_as_its_module(&proj, &nested, &lib.join("My/Challenge.olean")).unwrap();
        // The same file by another spelling of its path.
        built_as_its_module(&proj, &nested, &lib.join("My/../My/Challenge.olean")).unwrap();
        // Another module of the project, and the module of that name of a dependency.
        for other in [
            lib.join("Challenge.olean"),
            own_lib(&dep).join("My/Challenge.olean"),
        ] {
            let e = built_as_its_module(&proj, &nested, &other)
                .unwrap_err()
                .to_string();
            assert!(
                e.starts_with(
                    "Lake does not build `My/Challenge.lean` as the module `My.Challenge` of \
                     this project: "
                ),
                "{e}"
            );
            // What Lake built, and what is read.
            assert!(e.contains(&format!("`{}`", other.display())), "{e}");
            let read = lib.join("My/Challenge.olean");
            assert!(e.contains(&format!("`{}`", read.display())), "{e}");
        }
        // The module's place in the project is empty: a library with a `srcDir` builds
        // `src/Other.lean` as `Other`.
        std::fs::write(lib.join("Other.olean"), "").unwrap();
        let moved = project_file("src/Other.lean");
        let e = built_as_its_module(&proj, &moved, &lib.join("Other.olean"))
            .unwrap_err()
            .to_string();
        assert!(
            e.contains("as the module `src.Other` of this project"),
            "{e}"
        );
        // A file Lake names and did not make.
        let e = built_as_its_module(&proj, &nested, &lib.join("My/Missing.olean")).unwrap_err();
        assert!(
            format!("{e:#}").contains("and that file cannot be read"),
            "{e:#}"
        );
    }

    fn query(succeeded: bool, stdout: &str, stderr: &str) -> Query {
        Query {
            command: "lake query --json ./My/Challenge.lean:olean ./My/Challenge.lean:setup"
                .to_string(),
            succeeded,
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        }
    }

    #[test]
    fn a_query_that_fails_is_a_build_that_fails() {
        use crate::advice::kind_of;
        let dir = tempfile::tempdir().unwrap();
        let log = dir.path().join("lake.log");
        let file = project_file("My/Challenge.lean");
        let lake_said = "error: My/Challenge.lean:1:8: unknown identifier 'secret'\n";
        let failed = query(false, "", lake_said);
        // The Challenge's build: its kind, and Lake's words on the terminal.
        let e = failed
            .built(dir.path(), &file, &[], &log, true)
            .unwrap_err();
        assert_eq!(kind_of(&e), Kind::PublicBuild);
        let said = format!("{e:#}");
        assert!(
            said.starts_with(
                "`lake query --json ./My/Challenge.lean:olean ./My/Challenge.lean:setup` \
                 failed (full log: "
            ),
            "{said}"
        );
        assert!(said.contains("unknown identifier 'secret'"), "{said}");
        // The proof's build: its kind, and Lake's words in the log only.
        std::fs::remove_file(&log).unwrap();
        let e = failed
            .built(dir.path(), &file, &[], &log, false)
            .unwrap_err();
        assert_eq!(kind_of(&e), Kind::ProofBuild);
        let said = format!("{e:#}");
        assert!(!said.contains("secret"), "{said}");
        assert!(said.contains(&log.display().to_string()), "{said}");
        assert_eq!(std::fs::read_to_string(&log).unwrap(), lake_said);
    }

    #[test]
    fn an_answer_that_is_no_path_stays_in_the_log_of_a_private_build() {
        use crate::advice::kind_of;
        let dir = tempfile::tempdir().unwrap();
        let log = dir.path().join("lake.log");
        let file = project_file("My/Challenge.lean");
        let odd = query(
            true,
            "theorem secret : 1 = 1\n",
            "warning: unused `secret`\n",
        );
        let e = odd.built(dir.path(), &file, &[], &log, false).unwrap_err();
        let said = format!("{e:#}");
        assert!(!said.contains("secret"), "{said}");
        assert!(said.contains(&log.display().to_string()), "{said}");
        let kept = std::fs::read_to_string(&log).unwrap();
        assert!(
            kept.contains("theorem secret") && kept.contains("warning: unused"),
            "{kept}"
        );
        // No advice of its own: it is no failed build, and no file in the wrong place.
        assert_eq!(kind_of(&e), Kind::Other);
        // The Challenge's is public, and is quoted.
        let e = odd.built(dir.path(), &file, &[], &log, true).unwrap_err();
        assert!(format!("{e:#}").contains("theorem secret : 1 = 1"), "{e:#}");
    }

    #[test]
    fn an_answer_is_held_to_the_module_of_the_project() {
        use crate::advice::kind_of;
        let dir = tempfile::tempdir().unwrap();
        let proj = dir.path().canonicalize().unwrap();
        let log = proj.join("lake.log");
        let lib = own_lib(&proj);
        std::fs::create_dir_all(lib.join("My")).unwrap();
        std::fs::write(lib.join("My/Challenge.olean"), "").unwrap();
        std::fs::write(lib.join("Challenge.olean"), "").unwrap();
        let file = project_file("My/Challenge.lean");
        let answer = |olean: &Path| {
            let json = serde_json::to_string(&olean.display().to_string()).unwrap();
            let setup = setup_json("My.Challenge", false, &[]);
            query(true, &format!("{json}\n{setup}\n"), "warning: replayed\n")
        };
        let built = answer(&lib.join("My/Challenge.olean"))
            .built(&proj, &file, &[], &log, false)
            .unwrap();
        assert_eq!(built.len(), 1);
        assert_eq!(built[0].module, "My.Challenge");
        let e = answer(&lib.join("Challenge.olean"))
            .built(&proj, &file, &[], &log, false)
            .unwrap_err();
        assert_eq!(kind_of(&e), Kind::NotItsModule);
        assert!(!log.exists());
    }

    /// The files of a module of the module system, as Lake lists them, in `lib`.
    fn all_parts(lib: &str, module: &str) -> Vec<Vec<PathBuf>> {
        let at = |suffix: &str| PathBuf::from(format!("{lib}/{module}.{suffix}"));
        vec![
            vec![at("olean"), at("olean.server"), at("olean.private")],
            vec![at("ir.sig"), at("ir")],
        ]
    }

    #[test]
    fn a_module_has_one_set_of_files() {
        let mut named = Named::default();
        named
            .add("Lib.Defs", &[vec!["/a/Lib/Defs.olean".into()]])
            .unwrap();
        named.add("Lib.Mod", &all_parts("/a/Lib", "Mod")).unwrap();
        // Named again with the same file, with fewer parts, and with a part more.
        named
            .add("Lib.Defs", &[vec!["/a/Lib/Defs.olean".into()]])
            .unwrap();
        named
            .add("Lib.Mod", &[vec!["/a/Lib/Mod.olean".into()]])
            .unwrap();
        named.add("Lib.Defs", &all_parts("/a/Lib", "Defs")).unwrap();
        assert_eq!(named.modules().collect::<Vec<_>>(), ["Lib.Defs", "Lib.Mod"]);
        assert_eq!(named.olean("Lib.Mod"), Some(Path::new("/a/Lib/Mod.olean")));
        assert_eq!(named.olean("Lib"), None);
        let of_mod: Vec<_> = named
            .files()
            .filter(|(module, _, _)| *module == "Lib.Mod")
            .map(|(_, suffix, file)| (suffix, file.to_path_buf()))
            .collect();
        assert_eq!(
            of_mod,
            [
                ("ir", PathBuf::from("/a/Lib/Mod.ir")),
                ("ir.sig", PathBuf::from("/a/Lib/Mod.ir.sig")),
                ("olean", PathBuf::from("/a/Lib/Mod.olean")),
                ("olean.private", PathBuf::from("/a/Lib/Mod.olean.private")),
                ("olean.server", PathBuf::from("/a/Lib/Mod.olean.server")),
            ]
        );
        assert_eq!(named.files().count(), 10);
        // Another file for a part that is there.
        let e = named
            .add("Lib.Defs", &[vec!["/b/Lib/Defs.olean".into()]])
            .unwrap_err()
            .to_string();
        assert_eq!(
            e,
            "Lake names two files as the `.olean` of the module `Lib.Defs`: \
             `/a/Lib/Defs.olean` and `/b/Lib/Defs.olean`"
        );
        let mut other = all_parts("/a/Lib", "Mod");
        other[0][2] = "/b/Lib/Mod.olean.private".into();
        assert!(named.add("Lib.Mod", &other).is_err());
        // Lists that are not a module's.
        for bad in [
            vec![],
            vec![vec![]],
            vec![vec!["a".into(), "b".into(), "c".into(), "d".into()]],
            vec![vec!["a".into()], vec!["b".into(), "c".into(), "d".into()]],
            vec![vec!["a".into()], vec![], vec![]],
        ] {
            let bad: Vec<Vec<PathBuf>> = bad;
            assert!(Named::default().add("M", &bad).is_err(), "{bad:?}");
        }
        for name in ["", "A..B", "../A", "a/b"] {
            let e = Named::default().add(name, &[vec!["x".into()]]);
            assert!(e.is_err(), "{name}");
        }
    }

    /// A [`Built`] as Lake answers for it.
    fn built_as(module: &str, olean: &Path, setup: &str) -> Built {
        Built {
            module: module.to_string(),
            olean: olean.to_path_buf(),
            setup: serde_json::from_str(setup).unwrap(),
        }
    }

    #[test]
    fn what_is_read_is_what_the_setups_list() {
        let p = Path::new("/p");
        let dep = "/p/.lake/packages/library/.lake/build/lib/lean";
        let defs = format!("{dep}/Lib/Defs.olean");
        let challenge = built_as(
            "Challenge",
            Path::new("/p/.lake/build/lib/lean/Challenge.olean"),
            &setup_json("Challenge", false, &[("Lib.Defs", &[&[&defs]])]),
        );
        // A `--public-module` of a dependency, which imports what the Challenge imports
        // and one module more.
        let extra = built_as(
            "Lib.Extra",
            Path::new(&format!("{dep}/Lib/Extra.olean")),
            &setup_json(
                "Lib.Extra",
                false,
                &[
                    ("Lib.Defs", &[&[&defs]]),
                    ("Lib.More", &[&[&format!("{dep}/Lib/More.olean")]]),
                ],
            ),
        );
        let named = named_by_setups(p, &[challenge, extra]).unwrap();
        assert_eq!(
            named.modules().collect::<Vec<_>>(),
            ["Challenge", "Lib.Defs", "Lib.Extra", "Lib.More"]
        );
        assert_eq!(
            named.olean("Challenge"),
            Some(Path::new("/p/.lake/build/lib/lean/Challenge.olean"))
        );
        assert_eq!(named.olean("Lib.Defs"), Some(Path::new(&defs)));
        // Two targets that Lake has read one module from two files.
        let other = built_as(
            "Other",
            Path::new("/p/.lake/build/lib/lean/Other.olean"),
            &setup_json(
                "Other",
                false,
                &[("Lib.Defs", &[&["/elsewhere/Lib/Defs.olean"]])],
            ),
        );
        let challenge = built_as(
            "Challenge",
            Path::new("/p/.lake/build/lib/lean/Challenge.olean"),
            &setup_json("Challenge", false, &[("Lib.Defs", &[&[&defs]])]),
        );
        let e = named_by_setups(p, &[challenge, other]).unwrap_err();
        assert!(
            e.to_string()
                .starts_with("Lake names two files as the `.olean` of the module `Lib.Defs`"),
            "{e}"
        );
        // A path Lake gives from the project's directory is one under it.
        let relative = built_as(
            "Challenge",
            Path::new(".lake/build/lib/lean/Challenge.olean"),
            &setup_json(
                "Challenge",
                false,
                &[("Defs", &[&[".lake/build/lib/lean/Defs.olean"]])],
            ),
        );
        let named = named_by_setups(p, &[relative]).unwrap();
        assert_eq!(
            named.olean("Defs"),
            Some(Path::new("/p/.lake/build/lib/lean/Defs.olean"))
        );
        assert_eq!(
            named.olean("Challenge"),
            Some(Path::new("/p/.lake/build/lib/lean/Challenge.olean"))
        );
    }

    #[test]
    fn what_a_module_of_the_module_system_reads_is_what_its_importer_is_given() {
        let dir = tempfile::tempdir().unwrap();
        let p = dir.path().canonicalize().unwrap();
        let lib = own_lib(&p);
        std::fs::create_dir_all(&lib).unwrap();
        for file in ["Challenge.olean", "Mid.olean", "Priv.olean"] {
            std::fs::write(lib.join(file), "").unwrap();
        }
        let lib_str = lib.display().to_string();
        let parts = |module: &str| -> Vec<Vec<String>> {
            all_parts(&lib_str, module)
                .into_iter()
                .map(|files| files.into_iter().map(|f| f.display().to_string()).collect())
                .collect()
        };
        let importer = |name: &str, is_module: bool| -> Setup {
            serde_json::from_value(serde_json::json!({
                "name": name, "isModule": is_module,
                "importArts": {
                    "Challenge": parts("Challenge"), "Mid": parts("Mid"), "Priv": parts("Priv"),
                },
            }))
            .unwrap()
        };
        // The Challenge's own setup, which lacks `Priv` and every private part.
        let built = || {
            vec![built_as(
                "Challenge",
                &lib.join("Challenge.olean"),
                &setup_json(
                    "Challenge",
                    true,
                    &[(
                        "Mid",
                        &[&[
                            &format!("{lib_str}/Mid.olean"),
                            &format!("{lib_str}/Mid.olean.server"),
                        ]],
                    )],
                ),
            )]
        };
        let named = named_by_importer(&p, &built(), &importer("_unknown", false)).unwrap();
        assert_eq!(
            named.modules().collect::<Vec<_>>(),
            ["Challenge", "Mid", "Priv"]
        );
        assert_eq!(named.files().count(), 15);
        assert!(named
            .files()
            .any(|(module, suffix, _)| module == "Priv" && suffix == "olean.private"));
        // A file that Lake knows as a module of the workspace, or as a module of the module
        // system, is not given what an export reads.
        for (name, is_module) in [("Importer", false), ("_unknown", true)] {
            let e = named_by_importer(&p, &built(), &importer(name, is_module)).unwrap_err();
            assert!(
                e.to_string()
                    .starts_with("`lake setup-file` took the file it was given for"),
                "{e}"
            );
        }
        // The name resolves to another module than the one that was built, or to none.
        let elsewhere = dir.path().join("elsewhere");
        std::fs::create_dir_all(&elsewhere).unwrap();
        std::fs::write(elsewhere.join("Challenge.olean"), "").unwrap();
        let other = vec![built_as(
            "Challenge",
            &elsewhere.join("Challenge.olean"),
            &setup_json("Challenge", true, &[]),
        )];
        let e = named_by_importer(&p, &other, &importer("_unknown", false)).unwrap_err();
        assert!(
            e.to_string()
                .starts_with("Lake builds the module `Challenge` to `")
                && e.to_string()
                    .contains("and has a file that imports it read `"),
            "{e}"
        );
        let unknown = vec![built_as(
            "Unknown",
            &lib.join("Unknown.olean"),
            &setup_json("Unknown", true, &[]),
        )];
        let e = named_by_importer(&p, &unknown, &importer("_unknown", false)).unwrap_err();
        assert!(e.to_string().ends_with("read no file for it"), "{e}");
    }

    /// A [`Named`] of three modules whose files are in `lib`, which is made: `Challenge`,
    /// `Lib.Defs` and a module of the module system, `Lib.«a.b».Mod`.
    fn named_in(lib: &Path) -> Named {
        std::fs::create_dir_all(lib.join("Lib/a.b")).unwrap();
        let mut named = Named::default();
        for (module, file) in [("Challenge", "Challenge"), ("Lib.Defs", "Lib/Defs")] {
            let olean = lib.join(format!("{file}.olean"));
            std::fs::write(&olean, module).unwrap();
            named.add(module, &[vec![olean]]).unwrap();
        }
        let parts = all_parts(&lib.join("Lib/a.b").display().to_string(), "Mod");
        for file in parts.iter().flatten() {
            std::fs::write(file, "part").unwrap();
        }
        named.add("Lib.«a.b».Mod", &parts).unwrap();
        named
    }

    /// Every entry under `dir`, as its path from there; a link with what it points to.
    fn entries(dir: &Path) -> Vec<(String, Option<PathBuf>)> {
        let mut found = Vec::new();
        let mut todo = vec![dir.to_path_buf()];
        while let Some(d) = todo.pop() {
            for entry in std::fs::read_dir(&d).unwrap() {
                let path = entry.unwrap().path();
                let rel = path.strip_prefix(dir).unwrap().display().to_string();
                match std::fs::read_link(&path) {
                    Ok(target) => found.push((rel, Some(target))),
                    Err(_) => {
                        found.push((rel, None));
                        todo.push(path);
                    }
                }
            }
        }
        found.sort();
        found
    }

    #[test]
    fn a_module_directory_shows_the_named_files_and_nothing_else() {
        use std::os::unix::fs::PermissionsExt;
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path().canonicalize().unwrap();
        let lib = base.join("lib");
        let named = named_in(&lib);
        // Compiled files that Lake did not name, beside the ones it named.
        std::fs::write(lib.join("Lib/Stray.olean"), "").unwrap();
        std::fs::write(lib.join("Stray.olean"), "").unwrap();
        let at = base.join("private/modules");
        std::fs::create_dir_all(at.join("left/by/a/run")).unwrap();
        let modules = ModuleDir::at(at.clone(), &named).unwrap();
        assert_eq!(modules.path(), at);
        let mode = std::fs::metadata(&at).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o700);
        let link = |rel: &str| (rel.to_string(), Some(lib.join(rel)));
        // `Lib` has a file that is not named: it is a directory of the files that are. The
        // directory under it has none, and is shown whole.
        assert_eq!(
            entries(&at),
            [
                link("Challenge.olean"),
                ("Lib".to_string(), None),
                link("Lib/Defs.olean"),
                link("Lib/a.b"),
            ]
        );
        assert_eq!(
            std::fs::read_to_string(at.join("Lib/Defs.olean")).unwrap(),
            "Lib.Defs"
        );
        assert_eq!(
            std::fs::read_to_string(at.join("Lib/a.b/Mod.olean.private")).unwrap(),
            "part"
        );
        assert!(!at.join("Lib/Stray.olean").exists() && !at.join("Stray.olean").exists());
        drop(modules);
        assert!(!at.exists());
        // What a link showed is still there.
        assert!(lib.join("Lib/a.b/Mod.olean").is_file());
        // A file that Lake names and that is not there.
        std::fs::remove_file(lib.join("Lib/a.b/Mod.olean.private")).unwrap();
        let e = ModuleDir::at(at.clone(), &named).unwrap_err().to_string();
        assert!(
            e.starts_with("Lake names `") && e.ends_with("and no such file is there"),
            "{e}"
        );
        assert!(!at.exists());
    }

    /// What `named` shows in a new directory under `base`: every entry, as [`entries`] lists
    /// them.
    fn shown(base: &Path, named: &Named) -> Vec<(String, Option<PathBuf>)> {
        let at = base.join("shown");
        let modules = ModuleDir::at(at.clone(), named).unwrap();
        entries(modules.path())
    }

    #[test]
    fn a_directory_is_shown_whole_only_where_it_holds_nothing_else_that_is_compiled() {
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path().canonicalize().unwrap();
        let lib = base.join("lib");
        let named = named_in(&lib);
        let link = |rel: &str| (rel.to_string(), Some(lib.join(rel)));
        let whole = vec![link("Challenge.olean"), link("Lib")];
        // Nothing but the named files: the root's directory is one link. What Lake keeps
        // beside a compiled file is no compiled file, and neither is a directory of such.
        assert_eq!(shown(&base, &named), whole);
        for beside in [
            "Lib/Defs.ilean",
            "Lib/Defs.olean.hash",
            "Lib/Defs.trace",
            "Lib/a.b/Mod.c",
        ] {
            std::fs::write(lib.join(beside), "").unwrap();
        }
        std::fs::create_dir_all(lib.join("Lib/Docs/More")).unwrap();
        std::fs::write(lib.join("Lib/Docs/More/Notes.ilean"), "").unwrap();
        assert_eq!(shown(&base, &named), whole);
        // A compiled file that is not named, at each depth: the directory it is in, and
        // those above it, are made of the named files; the directories beside it stay whole.
        let files = vec![
            link("Challenge.olean"),
            ("Lib".to_string(), None),
            link("Lib/Defs.olean"),
            link("Lib/a.b"),
        ];
        for stray in [
            "Lib/Stray.olean",
            "Lib/Defs.olean.private",
            "Lib/STRAY.OLEAN",
            "Lib/Stray.ir",
            "Lib/Docs/More/Stray.olean.server",
        ] {
            std::fs::write(lib.join(stray), "").unwrap();
            assert_eq!(shown(&base, &named), files, "{stray}");
            std::fs::remove_file(lib.join(stray)).unwrap();
        }
        std::fs::write(lib.join("Lib/a.b/Stray.olean"), "").unwrap();
        assert_eq!(
            shown(&base, &named),
            [
                link("Challenge.olean"),
                ("Lib".to_string(), None),
                link("Lib/Defs.olean"),
                ("Lib/a.b".to_string(), None),
                link("Lib/a.b/Mod.ir"),
                link("Lib/a.b/Mod.ir.sig"),
                link("Lib/a.b/Mod.olean"),
                link("Lib/a.b/Mod.olean.private"),
                link("Lib/a.b/Mod.olean.server"),
            ]
        );
        std::fs::remove_file(lib.join("Lib/a.b/Stray.olean")).unwrap();
        // A link in the directory: what it would show is not looked into.
        std::os::unix::fs::symlink(base.join("elsewhere"), lib.join("Lib/More")).unwrap();
        assert_eq!(shown(&base, &named), files);
        std::fs::remove_file(lib.join("Lib/More")).unwrap();
        assert_eq!(shown(&base, &named), whole);
    }

    #[test]
    fn a_root_name_of_two_packages_is_shown_file_by_file() {
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path().canonicalize().unwrap();
        let (own, dep) = (base.join("own"), base.join("dep"));
        let mut named = Named::default();
        for (lib, module, file) in [
            (&own, "Lib.Local", "Lib/Local.olean"),
            (&dep, "Lib.Defs", "Lib/Defs.olean"),
            (&dep, "Lib.Sub.More", "Lib/Sub/More.olean"),
            (&dep, "Other.Defs", "Other/Defs.olean"),
        ] {
            let olean = lib.join(file);
            std::fs::create_dir_all(olean.parent().unwrap()).unwrap();
            std::fs::write(&olean, module).unwrap();
            named.add(module, &[vec![olean]]).unwrap();
        }
        assert_eq!(
            shown(&base, &named),
            [
                ("Lib".to_string(), None),
                (
                    "Lib/Defs.olean".to_string(),
                    Some(dep.join("Lib/Defs.olean"))
                ),
                (
                    "Lib/Local.olean".to_string(),
                    Some(own.join("Lib/Local.olean"))
                ),
                // What one package alone has under the name is shown whole.
                ("Lib/Sub".to_string(), Some(dep.join("Lib/Sub"))),
                ("Other".to_string(), Some(dep.join("Other"))),
            ]
        );
    }

    #[test]
    fn the_files_lean_reads_a_module_from() {
        for name in [
            "Defs.olean",
            "Defs.olean.server",
            "Defs.olean.private",
            "Defs.ir",
            "Defs.ir.sig",
            "DEFS.OLEAN",
            "a.b.olean",
        ] {
            assert!(is_compiled_file(std::ffi::OsStr::new(name)), "{name}");
        }
        for name in [
            "Defs.ilean",
            "Defs.olean.hash",
            "Defs.trace",
            "Defs.c",
            "olean",
            "Defs.oleans",
            "Defs.ir.hash",
        ] {
            assert!(!is_compiled_file(std::ffi::OsStr::new(name)), "{name}");
        }
    }

    #[test]
    fn a_module_directory_among_others_is_removed_when_no_run_holds_it() {
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path().canonicalize().unwrap();
        let named = named_in(&base.join("lib"));
        let shared = base.join("cache");
        std::fs::create_dir_all(&shared).unwrap();
        // What a run that was killed left, and what is not a module directory.
        let left = shared.join("modules-left");
        std::fs::create_dir_all(left.join("Lib")).unwrap();
        std::fs::write(shared.join("modules-file"), "").unwrap();
        std::fs::create_dir_all(shared.join("env-other")).unwrap();
        let first = ModuleDir::in_dir(&shared, &named).unwrap();
        assert!(!left.exists());
        assert!(shared.join("modules-file").exists() && shared.join("env-other").exists());
        // A second run beside the first leaves the first's alone.
        let second = ModuleDir::in_dir(&shared, &named).unwrap();
        assert_ne!(first.path(), second.path());
        for modules in [&first, &second] {
            assert!(modules.path().starts_with(&shared));
            assert_eq!(entries(modules.path()).len(), 2);
        }
        let (first_at, second_at) = (first.path().to_path_buf(), second.path().to_path_buf());
        drop(second);
        assert!(first_at.exists() && !second_at.exists());
        drop(first);
        assert!(!first_at.exists());
    }

    #[test]
    fn root_names_of_a_library() {
        let dir = tempfile::tempdir().unwrap();
        let lib = dir.path().join("lib/lean");
        std::fs::create_dir_all(lib.join("Std/Data")).unwrap();
        std::fs::create_dir_all(lib.join("Lean")).unwrap();
        for file in [
            "Init.olean",
            "Init.ilean",
            "Std.olean",
            "Leanc.olean",
            "libInit.a",
        ] {
            std::fs::write(lib.join(file), "").unwrap();
        }
        let roots = root_names(&lib).unwrap();
        assert_eq!(
            roots.iter().map(String::as_str).collect::<Vec<_>>(),
            ["Init", "Lean", "Leanc", "Std"]
        );
        assert!(root_names(&lib.join("missing")).is_err());
        // A package's library directory: its own roots claim nothing of the toolchain's.
        let package = dir.path().join("package");
        std::fs::create_dir_all(package.join("Lib")).unwrap();
        std::fs::write(package.join("Lib.olean"), "").unwrap();
        std::fs::write(package.join("Standard.olean"), "").unwrap();
        std::fs::write(package.join("Std.ilean"), "").unwrap();
        assert_eq!(claims_a_root(&package, &roots), None);
        assert_eq!(claims_a_root(&package.join("missing"), &roots), None);
        // A directory of a root's name, even an empty one, and a root's `.olean`.
        std::fs::create_dir_all(package.join("Std")).unwrap();
        assert_eq!(
            claims_a_root(&package, &roots),
            Some((package.join("Std"), "Std"))
        );
        std::fs::remove_dir(package.join("Std")).unwrap();
        std::fs::write(package.join("Leanc.olean"), "").unwrap();
        assert_eq!(
            claims_a_root(&package, &roots),
            Some((package.join("Leanc.olean"), "Leanc"))
        );
        std::fs::remove_file(package.join("Leanc.olean")).unwrap();
        // A link that points nowhere is an entry all the same.
        std::os::unix::fs::symlink("nowhere", package.join("Init")).unwrap();
        assert_eq!(
            claims_a_root(&package, &roots),
            Some((package.join("Init"), "Init"))
        );
    }

    #[test]
    fn a_module_of_the_workspace_under_a_toolchain_name_is_refused() {
        use crate::advice::kind_of;
        let roots: BTreeSet<String> = ["Init", "Lean", "Std"].map(String::from).into();
        let named = |modules: &[&str]| {
            let mut named = Named::default();
            for module in modules {
                let olean = PathBuf::from(format!("/lib/{module}.olean"));
                named.add(module, &[vec![olean]]).unwrap();
            }
            named
        };
        // Names that merely resemble one, and one in any place but the root.
        let own = named(&[
            "Challenge",
            "Lib.Std.Defs",
            "Standard",
            "«Std.Extra»",
            "std.Defs",
        ]);
        refuse_toolchain_modules(&own, &roots).unwrap();
        for module in ["Std", "Std.Extra", "Lean.Elab.Mine", "«Init».Data"] {
            let e = refuse_toolchain_modules(&named(&["Challenge", module]), &roots).unwrap_err();
            assert_eq!(kind_of(&e), Kind::ToolchainName, "{module}");
            let said = e.to_string();
            let starts = format!(
                "the workspace has a module `{module}` of its own (Lake builds it to \
                 `/lib/{module}.olean`), under the root name `"
            );
            assert!(
                said.starts_with(&starts) && said.ends_with("` of the toolchain's own library"),
                "{said}"
            );
        }
    }

    #[test]
    fn a_module_that_was_not_shown_is_told_from_another_failure() {
        use crate::advice::kind_of;
        let prefix = "uncaught exception: unknown module prefix 'Ghost'\n\n\
            No directory 'Ghost' or file 'Ghost.olean' in the search path entries:\n\
            /cache/modules-x1\n/toolchain/lib/lean\n";
        assert_eq!(
            not_named_in(prefix).as_deref(),
            Some("a module under the name `Ghost`")
        );
        let object = "uncaught exception: object file '/cache/modules-x1/Lib/Ghost.olean' of \
            module Lib.Ghost does not exist\n";
        assert_eq!(
            not_named_in(object).as_deref(),
            Some("the module `Lib.Ghost`")
        );
        for other in [
            "",
            "uncaught exception: failed to read file '/x/Lib/Defs.olean', invalid header\n",
            "error: unknown constant 'Ghost'\n",
        ] {
            assert_eq!(not_named_in(other), None, "{other}");
        }
        let e = not_named("the module `Lib.Ghost`");
        assert_eq!(kind_of(&e), Kind::UndeclaredModule);
        assert!(
            e.to_string().starts_with(
                "the module `Lib.Ghost` is imported, and Lake names no compiled file for it: "
            ),
            "{e}"
        );
    }

    #[test]
    fn what_a_private_build_reads_is_said_in_its_log() {
        use crate::advice::kind_of;
        let dir = tempfile::tempdir().unwrap();
        let log = dir.path().join("lake.log");
        let e = in_the_log(
            not_named("the module `Secret.Lemma`"),
            "`MyProof.lean`",
            &log,
        );
        assert_eq!(kind_of(&e), Kind::UndeclaredModule);
        let said = e.to_string();
        assert!(
            said.starts_with("the compiled modules that `MyProof.lean` reads are not as Lake names them; details in ")
                && said.contains(&log.display().to_string()),
            "{said}"
        );
        assert!(!said.contains("Secret"), "{said}");
        let kept = std::fs::read_to_string(&log).unwrap();
        assert!(
            kept.starts_with("the module `Secret.Lemma` is imported"),
            "{kept}"
        );
        // An error without a kind stays one.
        let e = in_the_log(anyhow!("Lake names two files"), "`MyProof.lean`", &log);
        assert_eq!(kind_of(&e), Kind::Other);
        // A log that cannot be written is said, and the details are not.
        let e = in_the_log(
            not_named("the module `Secret.Lemma`"),
            "`MyProof.lean`",
            dir.path(),
        );
        assert!(
            e.to_string().contains("could not be written to") && !e.to_string().contains("Secret"),
            "{e}"
        );
    }

    #[test]
    fn toolchain_modules() {
        let dir = tempfile::tempdir().unwrap();
        let lib = dir.path().join("lib/lean");
        std::fs::create_dir_all(lib.join("Std/Data")).unwrap();
        std::fs::create_dir_all(dir.path().join("bin")).unwrap();
        for f in ["Init.olean", "Std.olean", "Std/Data/HashMap.olean"] {
            std::fs::write(lib.join(f), "").unwrap();
        }
        let tc = Toolchain {
            bin: dir.path().join("bin"),
            version: String::new(),
            lake_cache: None,
        };
        assert!(tc.ships_module("Init"));
        assert!(tc.ships_module("Std"));
        assert!(tc.ships_module("Std.Data.HashMap"));
        assert!(!tc.ships_module("Std.Data"));
        assert!(!tc.ships_module("Challenge"));
        assert!(!tc.ships_module("Mathlib"));
        assert!(!tc.ships_module("«Std»"));
        assert!(!tc.ships_module(""));
        assert!(!tc.ships_module("Std..HashMap"));
    }

    /// The variables `command` sets for its child, and those it removes.
    fn env_of(command: &Command) -> BTreeMap<String, Option<String>> {
        command
            .get_envs()
            .map(|(name, value)| {
                let text = |s: &std::ffi::OsStr| s.to_string_lossy().into_owned();
                (text(name), value.map(text))
            })
            .collect()
    }

    #[test]
    fn from_source_takes_package_names_and_has_lake_compile_locally() {
        let dir = tempfile::tempdir().unwrap();
        let mut tc = Toolchain {
            bin: dir.path().join("bin"),
            version: String::new(),
            lake_cache: None,
        };
        let only_from_source = ["LAKE_NO_CACHE", "LAKE_ARTIFACT_CACHE", "LAKE_CACHE_DIR"];
        // No package named: nothing is run, and Lake is run as it always is.
        tc.compile_from_source(dir.path(), &[]).unwrap();
        let env = env_of(&tc.lake(dir.path()).unwrap());
        assert_eq!(env["LAKE_RESTORE_ARTIFACTS"].as_deref(), Some("true"));
        assert!(only_from_source.iter().all(|name| !env.contains_key(*name)));
        // What is no name of a package is refused before Lake is run.
        for odd in ["", "-x", "--no-build"] {
            let names = ["library".to_string(), odd.to_string()];
            let e = tc.compile_from_source(dir.path(), &names).unwrap_err();
            assert!(e.to_string().starts_with("--from-source: `"), "{e}");
            assert!(tc.lake_cache.is_none());
        }
        // Asked for: no download of a prebuilt package, and an artifact cache that is off
        // and empty.
        tc.lake_cache = Some(tempfile::tempdir().unwrap());
        let cache = tc.lake_cache.as_ref().unwrap().path().to_path_buf();
        let env = env_of(&tc.lake(dir.path()).unwrap());
        assert_eq!(env["LAKE_RESTORE_ARTIFACTS"].as_deref(), Some("true"));
        assert_eq!(env["LAKE_NO_CACHE"].as_deref(), Some("true"));
        assert_eq!(env["LAKE_ARTIFACT_CACHE"].as_deref(), Some("false"));
        assert_eq!(
            env["LAKE_CACHE_DIR"].as_deref(),
            Some(&*cache.to_string_lossy())
        );
        assert_eq!(std::fs::read_dir(&cache).unwrap().count(), 0);
    }

    #[test]
    fn manifest_packages() {
        let text = r#"{"version":"1.2.0","packagesDir":".lake/packages","packages":[
            {"type":"git","name":"mathlib","rev":"0f1e2d","subDir":null},
            {"type":"git","name":"sub","subDir":"lib"},
            {"type":"path","name":"local","dir":"../local"}]}"#;
        let p = Path::new("/proj");
        let deps = parse_manifest(p, text).unwrap();
        // The git dependencies: a `path` dependency is not among them.
        assert_eq!(
            deps,
            [
                GitDependency {
                    name: "mathlib".to_string(),
                    checkout: PathBuf::from("/proj/.lake/packages/mathlib"),
                    rev: Some("0f1e2d".to_string()),
                },
                // A package in a subdirectory of its repository: the checkout is the
                // repository's.
                GitDependency {
                    name: "sub".to_string(),
                    checkout: PathBuf::from("/proj/.lake/packages/sub"),
                    rev: None,
                },
            ]
        );
        // Another directory for the packages, and a manifest without any.
        let elsewhere = r#"{"packagesDir":"deps","packages":[{"type":"git","name":"a"}]}"#;
        assert_eq!(
            parse_manifest(p, elsewhere).unwrap()[0].checkout,
            PathBuf::from("/proj/deps/a")
        );
        assert!(parse_manifest(p, r#"{"version":"1.2.0"}"#)
            .unwrap()
            .is_empty());
        assert!(parse_manifest(p, "not json").is_err());
    }

    /// `git <args>` in `dir`, for a test that makes a repository.
    fn git_do(dir: &Path, args: &[&str]) {
        let done = Command::new("git")
            .arg("-C")
            .arg(dir)
            .args(["-c", "user.name=test", "-c", "user.email=test@localhost"])
            .args(args)
            .output()
            .unwrap();
        assert!(
            done.status.success(),
            "git {args:?}: {}",
            String::from_utf8_lossy(&done.stderr)
        );
    }

    /// Write the manifest of `project`: its one git dependency, `library`, pinned at the
    /// commit its checkout is at.
    fn pin_the_checkout(project: &Path) {
        let checkout = project.join(".lake/packages/library");
        let head = git(&checkout, &["rev-parse", "HEAD"]).unwrap();
        std::fs::write(
            project.join("lake-manifest.json"),
            format!(
                r#"{{"version":"1.2.0","packagesDir":".lake/packages","packages":[
                {{"type":"git","name":"library","rev":"{}","subDir":null}}]}}"#,
                String::from_utf8(head).unwrap().trim()
            ),
        )
        .unwrap();
    }

    /// A project in `dir` with one git dependency, `library`, checked out with one source
    /// file and one commit, which the manifest pins; the project's directory and the
    /// checkout.
    fn project_with_a_git_dependency(dir: &Path) -> (PathBuf, PathBuf) {
        let project = dir.canonicalize().unwrap().join("project");
        let checkout = project.join(".lake/packages/library");
        std::fs::create_dir_all(checkout.join("Lib")).unwrap();
        std::fs::write(checkout.join("Lib/Defs.lean"), "def secret : Nat := 1\n").unwrap();
        std::fs::write(checkout.join(".gitignore"), "/.lake\n").unwrap();
        git_do(&checkout, &["init", "-q"]);
        git_do(&checkout, &["add", "-A"]);
        git_do(&checkout, &["commit", "-q", "-m", "sources"]);
        pin_the_checkout(&project);
        (project, checkout)
    }

    #[test]
    fn a_repository_with_compiled_files_is_refused() {
        use crate::advice::kind_of;
        let dir = tempfile::tempdir().unwrap();
        let (project, checkout) = project_with_a_git_dependency(dir.path());
        check_dependencies(&project).unwrap();
        // What Lake builds there, and the repository ignores, is no file of the repository.
        let lib = checkout.join(".lake/build/lib/lean/Lib");
        std::fs::create_dir_all(&lib).unwrap();
        std::fs::write(lib.join("Defs.olean"), "built here").unwrap();
        check_dependencies(&project).unwrap();
        // The same file, tracked.
        git_do(
            &checkout,
            &["add", "-f", ".lake/build/lib/lean/Lib/Defs.olean"],
        );
        git_do(&checkout, &["commit", "-q", "-m", "a compiled file"]);
        pin_the_checkout(&project);
        let e = check_dependencies(&project).unwrap_err();
        assert_eq!(kind_of(&e), Kind::CompiledInRepository);
        let said = format!("{e:#}");
        assert!(
            said.starts_with(
                "the dependency `library` carries compiled files in its repository: it tracks \
                 `.lake/build/lib/lean/Lib/Defs.olean` (in `"
            ),
            "{said}"
        );
        assert!(said.contains(&checkout.display().to_string()), "{said}");
    }

    #[test]
    fn a_compiled_file_is_one_wherever_the_repository_has_it() {
        use crate::advice::kind_of;
        for (tracked, more) in [
            // A build directory under another name, a package in a subdirectory, and a
            // module's further parts.
            (&["out/Lib/Defs.olean"][..], ""),
            (&["sub/.lake/build/note.txt"][..], ""),
            (
                &["Lib/Defs.olean.private", "Lib/Defs.olean.server"][..],
                " and 1 more",
            ),
            // The directory by a name that a file system without case takes for it.
            (&[".Lake/build/lib/lean/Lib/Defs.trace"][..], ""),
            (&["Lib/DEFS.OLEAN"][..], ""),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let (project, checkout) = project_with_a_git_dependency(dir.path());
            for file in tracked {
                let at = checkout.join(file);
                std::fs::create_dir_all(at.parent().unwrap()).unwrap();
                std::fs::write(at, "").unwrap();
                git_do(&checkout, &["add", "-f", file]);
            }
            let e = check_dependencies(&project).unwrap_err();
            assert_eq!(kind_of(&e), Kind::CompiledInRepository, "{tracked:?}");
            let said = format!("{e:#}");
            assert!(
                said.contains(&format!("it tracks `{}`{more} (in `", tracked[0])),
                "{said}"
            );
        }
        // A link in the directory's place is a file the repository tracks there.
        let dir = tempfile::tempdir().unwrap();
        let (project, checkout) = project_with_a_git_dependency(dir.path());
        std::os::unix::fs::symlink("prebuilt", checkout.join(".lake")).unwrap();
        git_do(&checkout, &["add", "-f", ".lake"]);
        let e = check_dependencies(&project).unwrap_err();
        assert!(
            format!("{e:#}").contains("it tracks `.lake` (in `"),
            "{e:#}"
        );
        // Sources whose names merely resemble one are none.
        let dir = tempfile::tempdir().unwrap();
        let (project, checkout) = project_with_a_git_dependency(dir.path());
        for file in [
            "Lib/olean.lean",
            "Lib/Defs.oleans",
            "lake/Notes.md",
            "x.lake/y",
        ] {
            let at = checkout.join(file);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, "").unwrap();
            git_do(&checkout, &["add", "-f", file]);
        }
        git_do(&checkout, &["commit", "-q", "-m", "more sources"]);
        pin_the_checkout(&project);
        check_dependencies(&project).unwrap();
    }

    #[test]
    fn a_checkout_with_local_changes_is_refused() {
        use crate::advice::kind_of;
        let refusal = |project: &Path| {
            let e = check_dependencies(project).unwrap_err();
            assert_eq!(kind_of(&e), Kind::DependencyChanged);
            format!("{e:#}")
        };
        let dir = tempfile::tempdir().unwrap();
        let (project, checkout) = project_with_a_git_dependency(dir.path());
        check_dependencies(&project).unwrap();
        // What Lake writes into a package is no change, with a `.gitignore` for it or
        // without one, and neither is a file the repository ignores.
        std::fs::create_dir_all(checkout.join(".lake/build/lib/lean")).unwrap();
        std::fs::write(checkout.join(".lake/build/lib/lean/Lib.olean"), "").unwrap();
        check_dependencies(&project).unwrap();
        git_do(&checkout, &["rm", "-q", ".gitignore"]);
        git_do(&checkout, &["commit", "-q", "-m", "no .gitignore"]);
        pin_the_checkout(&project);
        check_dependencies(&project).unwrap();
        // A source that is edited.
        std::fs::write(checkout.join("Lib/Defs.lean"), "def secret : Nat := 2\n").unwrap();
        let said = refusal(&project);
        assert!(
            said.starts_with("the dependency `library` has local changes: `Lib/Defs.lean` (in `"),
            "{said}"
        );
        // The edit staged, and with it a file the repository does not have.
        git_do(&checkout, &["add", "Lib/Defs.lean"]);
        std::fs::write(checkout.join("Lib/More.lean"), "def more : Nat := 3\n").unwrap();
        let said = refusal(&project);
        assert!(
            said.contains("has local changes: `Lib/Defs.lean` and 1 more (in `"),
            "{said}"
        );
        // The edit committed: the checkout is clean, and no longer at the pinned commit.
        git_do(&checkout, &["add", "Lib"]);
        git_do(&checkout, &["commit", "-q", "-m", "an edit"]);
        let said = refusal(&project);
        assert!(
            said.starts_with("the dependency `library` is checked out at `")
                && said.contains("`, and `lake-manifest.json` pins `"),
            "{said}"
        );
        // Pinned there, it passes; a file removed from it does not.
        pin_the_checkout(&project);
        check_dependencies(&project).unwrap();
        std::fs::remove_file(checkout.join("Lib/More.lean")).unwrap();
        assert!(refusal(&project).contains("has local changes: `Lib/More.lean` (in `"));
    }

    #[test]
    fn the_changes_git_lists() {
        let files = |status: &[u8]| changed_files(status);
        assert!(files(b"").is_empty());
        assert_eq!(
            files(b" M Lib/Defs.lean\0?? Lib/New file.lean\0D  Old.lean\0"),
            ["Lib/Defs.lean", "Lib/New file.lean", "Old.lean"]
        );
        // A rename is one change, listed with the name the file has now.
        assert_eq!(
            files(b"R  New.lean\0Old.lean\0 M Other.lean\0"),
            ["New.lean", "Other.lean"]
        );
        // Lake's directory, of the package and of a package in a subdirectory; a file that
        // merely has the name in it is a change.
        assert_eq!(
            files(b"?? .lake/\0?? sub/.lake/\0?? .lake/build/x\0?? x.lake/\0?? .lakefile\0"),
            ["x.lake/", ".lakefile"]
        );
    }

    #[test]
    fn a_git_dependency_is_held_to_a_repository_of_its_own() {
        let dir = tempfile::tempdir().unwrap();
        let (project, checkout) = project_with_a_git_dependency(dir.path());
        // The project is a repository too, and the dependency's directory has lost its own:
        // git would answer there for the project's.
        git_do(&project, &["init", "-q"]);
        std::fs::remove_dir_all(checkout.join(".git")).unwrap();
        let e = check_dependencies(&project).unwrap_err().to_string();
        assert!(
            e.starts_with(
                "the dependency `library` is a git dependency in `lake-manifest.json`, and `"
            ) && e.contains("is not the checkout of a git repository"),
            "{e}"
        );
        // A directory that is in no repository at all, and one that is not there.
        std::fs::remove_dir_all(project.join(".git")).unwrap();
        assert!(check_dependencies(&project).is_err());
        std::fs::remove_dir_all(&checkout).unwrap();
        assert!(check_dependencies(&project).is_err());
        // A path dependency is not asked about, and a project without a manifest has none.
        std::fs::write(
            project.join("lake-manifest.json"),
            r#"{"version":"1.2.0","packages":[{"type":"path","name":"local","dir":"local"}]}"#,
        )
        .unwrap();
        check_dependencies(&project).unwrap();
        std::fs::remove_file(project.join("lake-manifest.json")).unwrap();
        check_dependencies(&project).unwrap();
    }

    #[test]
    fn the_files_a_refusal_names() {
        assert_eq!(git_paths(b"a b/c.olean\0d\0"), ["a b/c.olean", "d"]);
        assert!(git_paths(b"").is_empty());
        let files: Vec<String> = ["x", "y", "z"].iter().map(|f| f.to_string()).collect();
        assert_eq!(first_of(&files[..1]), "`x`");
        assert_eq!(first_of(&files), "`x` and 2 more");
    }
}
