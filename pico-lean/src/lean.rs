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
    /// The module of the file the list was asked for, where nothing else of the list reads
    /// it: no module that was asked for beside the file is that module, or imports it.
    apart: Option<String>,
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
        for (parts, suffixes) in files.iter().zip(ARTIFACT_SUFFIXES) {
            for (file, &suffix) in parts.iter().zip(suffixes) {
                self.add_part(module, suffix, file)?;
            }
        }
        Ok(())
    }

    /// Add `file` as the part of `module` that is read by `suffix`, or require it to be the
    /// file that is named for that part already.
    fn add_part(&mut self, module: &str, suffix: &'static str, file: &Path) -> Result<()> {
        let known = self.modules.entry(module.to_string()).or_default();
        match known.get(suffix) {
            Some(earlier) if !same_file(earlier, file) => bail!(
                "Lake names two files as the `.{suffix}` of the module `{module}`: `{}` and \
                 `{}`",
                earlier.display(),
                file.display()
            ),
            Some(_) => {}
            None => {
                known.insert(suffix, file.to_path_buf());
            }
        }
        Ok(())
    }

    /// Add every module of `other`: a module of both has one set of files.
    fn merge(&mut self, other: Named) -> Result<()> {
        for (module, files) in &other.modules {
            for (&suffix, file) in files {
                self.add_part(module, suffix, file)?;
            }
        }
        Ok(())
    }

    /// Every file but those of the module of the file the list was asked for, where that
    /// module is apart from the rest: what an export of the modules the file imports, and of
    /// the modules asked for beside it, reads. The public environment is exported from
    /// these, and so does not change with the Challenge's own file.
    pub fn files_besides_the_file(&self) -> impl Iterator<Item = (&str, &'static str, &Path)> {
        self.files()
            .filter(|(module, _, _)| Some(*module) != self.apart.as_deref())
    }

    /// The module of the file is read with the rest after all: a `--public-module` names it.
    pub fn the_file_is_read(&mut self) {
        self.apart = None;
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
            if !dir.is_dir() {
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

/// Whether `a` and `b` are one file, however each path is written.
fn same_file(a: &Path, b: &Path) -> bool {
    a == b
        || match (a.canonicalize(), b.canonicalize()) {
            (Ok(a), Ok(b)) => a == b,
            _ => false,
        }
}

/// A directory of this run alone, for its owner alone, removed on drop.
fn private_tempdir(prefix: &str) -> Result<tempfile::TempDir> {
    use std::os::unix::fs::PermissionsExt;
    Ok(tempfile::Builder::new()
        .prefix(prefix)
        .permissions(std::fs::Permissions::from_mode(0o700))
        .tempdir()?)
}

/// The path of the directory `dir` that does not depend on the directory a command runs in:
/// `leanexport` and `lean` run in the project's.
fn in_full(dir: &Path) -> Result<PathBuf> {
    dir.canonicalize()
        .with_context(|| format!("cannot read `{}`", dir.display()))
}

/// `path`, which is given in full, with its links resolved as far as it exists: the part
/// that is there as the file system has it, and what follows as it is written.
fn resolved_as_far_as_it_exists(path: &Path) -> Option<PathBuf> {
    let mut rest = Vec::new();
    let mut at = path;
    loop {
        if let Ok(there) = at.canonicalize() {
            return Some(rest.iter().rev().fold(there, |path, name| path.join(name)));
        }
        rest.push(at.file_name()?);
        at = at.parent()?;
    }
}

/// Whether `path` is `dir` or lies in it, the two as they are written or as they resolve.
/// A path that does not exist yet is resolved as far as it exists; one that leaves `dir`
/// again by a `..` does not lie in it.
fn is_within(path: &Path, dir: &Path) -> bool {
    let forms = |path: &Path| -> Vec<PathBuf> {
        let written = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
        let resolved = resolved_as_far_as_it_exists(&written);
        std::iter::once(written).chain(resolved).collect()
    };
    let dirs = forms(dir);
    forms(path).iter().any(|path| {
        dirs.iter().any(|dir| {
            path.strip_prefix(dir).is_ok_and(|rest| {
                !rest
                    .components()
                    .any(|c| c == std::path::Component::ParentDir)
            })
        })
    })
}

/// In a run with `--from-source`, Lake removes the build directory of each package that is
/// named ([`Toolchain::compile_from_source`]), the project's own where the project is
/// named, with all that is in it. An output directory in the project's `.lake` can go with
/// it, and with it a proof of an earlier run that `prove` keeps there. Such an `--out` is
/// refused, whichever package is named, before anything of the directory is made or moved.
pub fn refuse_an_output_in_lake(project: &Path, out: &Path, from_source: &[String]) -> Result<()> {
    let lake = project.join(".lake");
    if from_source.is_empty() || !is_within(out, &lake) {
        return Ok(());
    }
    Err(Kind::Usage.of(anyhow!(
        "--from-source: the output directory `{}` is in the project's `.lake` (`{}`). A run \
         with `--from-source` has Lake remove the build directory of each package it names, \
         with all that is in it, and an output directory there can go with it, with the \
         proofs it keeps. Give an `--out` outside `.lake`",
        out.display(),
        lake.display()
    )))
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
    /// Where [`Toolchain::compile_from_source`] was asked for: what this run gives Lake so
    /// that it compiles.
    from_source: Option<FromSource>,
}

/// The variable by which Lake is told not to fetch the prebuilt build of a package by itself.
const NO_CACHE: &str = "LAKE_NO_CACHE";

/// Whether `value`, the `LAKE_NO_CACHE` of the user's environment, says what Lake is to do:
/// it is one of the words Lake reads as yes or as no. A variable that is there without a
/// value, or with another word, is to Lake a variable that is not set.
fn says_what_lake_is_to_do(value: Option<&std::ffi::OsStr>) -> bool {
    const WORDS: [&str; 12] = [
        "y", "yes", "t", "true", "on", "1", "n", "no", "f", "false", "off", "0",
    ];
    value
        .and_then(std::ffi::OsStr::to_str)
        .is_some_and(|word| WORDS.contains(&word.to_lowercase().as_str()))
}

/// Whether the user has said, with `LAKE_NO_CACHE`, what Lake is to do.
fn the_user_chose_for_lake() -> bool {
    says_what_lake_is_to_do(std::env::var_os(NO_CACHE).as_deref())
}

/// What is added to the error of a failed build in a run in which this tool kept Lake from
/// fetching prebuilt builds, unless the build failed in the file it was for alone: the
/// failure can then be a package that cannot be compiled here. It says for which case it
/// is, names no file and quotes nothing of the build.
const NO_PREBUILT_BUILDS: &str = "note: for the case that what failed to compile is a package \
    the project depends on, and not a file of the project: pico-lean does not let Lake fetch \
    prebuilt builds of packages by itself, so a package that is not built yet is compiled \
    from its sources. A package that cannot be compiled on this machine is to be got first, \
    outside pico-lean: `lake exe cache get` where the project uses Mathlib's cache, or `lake \
    clean <package>` and then the `lake build` command above, which run by itself fetches a \
    prebuilt build for a package that has no build directory, if one is offered (the \
    package's release, or a build from Lean's package index). Then run this again: what is \
    built already is used as it is. `LAKE_NO_CACHE=false` in the environment turns this off";

/// Whether Lake's output `text` of a failed build names, as what failed, the module `module`
/// and nothing else: the build failed in the file it was for.
fn failed_in_the_file_alone(text: &str, module: &str) -> bool {
    let failed: Vec<&str> = text
        .lines()
        .skip_while(|line| line.trim() != "Some required targets logged failures:")
        .skip(1)
        .map_while(|line| line.strip_prefix("- "))
        .map(str::trim)
        .collect();
    !failed.is_empty()
        && failed
            .iter()
            .all(|target| unquoted(target) == unquoted(module))
}

/// What a run with `--from-source` gives Lake, in a directory of the run alone.
struct FromSource {
    dir: tempfile::TempDir,
}

/// The file, in the directory of a [`FromSource`], in which the `tar` of the run writes what
/// it was called with.
const ASKED_TO_UNPACK: &str = "asked-to-unpack";

/// The variable that names that file to the `tar` of the run ([`as_the_tar_of_a_run`]).
const RECORD_OF_TAR: &str = "PICO_LEAN_FROM_SOURCE_TAR_RECORD";

impl FromSource {
    /// The directory, with a `tar` in it that unpacks nothing: Lake unpacks the prebuilt
    /// archive of a package with the `tar` it finds on `PATH`, and no setting keeps it from
    /// an archive that a package's lakefile asks for by name (`needs = [":release"]`), or
    /// from one that an earlier run left beside the build directory. The `tar` of the run is
    /// this program under that name ([`as_the_tar_of_a_run`]): it records the call and
    /// fails, so the build fails where Lake would have unpacked.
    fn new() -> Result<Self> {
        let this = std::env::current_exe().context("cannot name the running program")?;
        Self::with_tar(&this)
    }

    /// As [`FromSource::new`], with `program` as the `tar`. It is a link to the program, so
    /// it runs wherever the program does, whether or not programs can be run from the
    /// directory the link is in. It is run once here, and the run is refused unless it
    /// fails and leaves its record: a `tar` that does not start would be passed over for the
    /// next one on `PATH`, which unpacks.
    fn with_tar(program: &Path) -> Result<Self> {
        let dir = private_tempdir("pico-lean-lake-")?;
        let made = Self { dir };
        std::fs::create_dir(made.cache())?;
        std::fs::create_dir(made.bin())?;
        let tar = made.bin().join("tar");
        std::os::unix::fs::symlink(program, &tar).with_context(|| {
            format!(
                "cannot make `{}`, the `tar` of a run with --from-source, a link to `{}`",
                tar.display(),
                program.display()
            )
        })?;
        let ran = Command::new(&tar)
            .arg("--version")
            .env(RECORD_OF_TAR, made.asked())
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
        let failed_as_meant = matches!(&ran, Ok(status) if status.code() == Some(1));
        if !(failed_as_meant && made.asked_to_unpack().is_some()) {
            return Err(Kind::Usage.of(anyhow!(
                "--from-source: this run gives Lake a `tar` that unpacks nothing, `{}`, and it \
                 does not run as it has to ({}). No run is made in which Lake could unpack a \
                 prebuilt archive after all; if the directory is one that programs cannot be \
                 run from, name another with TMPDIR",
                tar.display(),
                match ran {
                    Ok(status) => format!("it ended with {status}"),
                    Err(e) => format!("it did not start: {e}"),
                }
            )));
        }
        std::fs::remove_file(made.asked())?;
        Ok(made)
    }

    /// Lake's artifact cache for the run: empty, and the run's alone.
    fn cache(&self) -> PathBuf {
        self.dir.path().join("cache")
    }

    /// What is first on the `PATH` of the run's Lake.
    fn bin(&self) -> PathBuf {
        self.dir.path().join("bin")
    }

    fn asked(&self) -> PathBuf {
        self.dir.path().join(ASKED_TO_UNPACK)
    }

    /// The first call of `tar` that Lake made in the run, if it made one.
    fn asked_to_unpack(&self) -> Option<String> {
        let calls = std::fs::read_to_string(self.asked()).ok()?;
        calls.lines().next().map(str::to_string)
    }
}

/// What this program does where it is run as the `tar` of a `--from-source` run: under the
/// name `tar`, with the variable that names the record of the run. It writes what it was
/// called with to the record, unpacks nothing, and its exit status is that of a `tar` that
/// failed. `None` where the program is run as itself.
pub fn as_the_tar_of_a_run() -> Option<u8> {
    let mut args = std::env::args_os();
    let name = args.next()?;
    if Path::new(&name).file_name()? != "tar" {
        return None;
    }
    let record = std::env::var_os(RECORD_OF_TAR)?;
    let args: Vec<String> = args.map(|a| a.to_string_lossy().into_owned()).collect();
    let here = std::env::current_dir().unwrap_or_default();
    let written = record_a_call_of_tar(Path::new(&record), &here, &args);
    eprintln!("pico-lean: a run with --from-source unpacks no archive");
    // A call that could not be recorded has failed all the same.
    Some(if written.is_ok() { 1 } else { 2 })
}

/// Add the call `tar <args>`, made in the directory `here`, to `record`.
fn record_a_call_of_tar(record: &Path, here: &Path, args: &[String]) -> std::io::Result<()> {
    use std::io::Write;
    let mut record = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(record)?;
    writeln!(record, "in {}: tar {}", here.display(), args.join(" "))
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
            from_source: None,
        })
    }

    /// Whether it is this tool, and not the user or `--from-source`, that keeps Lake from
    /// fetching the prebuilt build of a package ([`Toolchain::lake`]).
    fn keeps_lake_from_fetching(&self) -> bool {
        self.from_source.is_none() && !the_user_chose_for_lake()
    }

    fn path_env(&self) -> Result<OsString> {
        let mut paths: Vec<PathBuf> = self.from_source.iter().map(FromSource::bin).collect();
        paths.push(self.bin.clone());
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
    /// Lake compiles with the Lean of its own toolchain, whatever the environment says of
    /// another (`LAKE_OVERRIDE_LEAN`, with `LEAN_SYSROOT` or `LEAN`).
    ///
    /// Lake does not fetch a prebuilt build of a package by itself (`LAKE_NO_CACHE`): left
    /// to itself it downloads one, without a word, for a package that is not built yet and
    /// that asks for its release or that Lean's package index serves a build of, and such
    /// files stand for the package's sources as a compiled file in a repository would. A
    /// package that is not built yet is compiled from its sources, and what is built
    /// already is used as it is. A user who sets the variable to a word Lake reads has it
    /// their way ([`says_what_lake_is_to_do`]).
    ///
    /// After [`Toolchain::compile_from_source`], Lake is also kept from the ways it has of
    /// getting a compiled file without compiling it: it does not fetch the prebuilt archive
    /// of a package by itself (`LAKE_NO_CACHE`), it takes no module from its artifact cache,
    /// which is off (`LAKE_ARTIFACT_CACHE`) and, for a package whose lakefile turns it on by
    /// itself, empty (`LAKE_CACHE_DIR`), and the `tar` it would unpack an archive with is
    /// one that fails ([`FromSource`]).
    fn lake(&self, project: &Path) -> Result<Command> {
        let mut lake = Command::new(self.bin.join("lake"));
        lake.current_dir(project)
            .env("PATH", self.path_env()?)
            .env("LAKE_RESTORE_ARTIFACTS", "true");
        // Lake compiles with the Lean it is installed with. These would have it look for
        // another.
        for variable in ["LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "LEAN"] {
            lake.env_remove(variable);
        }
        // Lake fetches no prebuilt build of a package by itself, unless the user says what
        // it is to do: a package that is not built yet is compiled from its sources.
        if !the_user_chose_for_lake() {
            lake.env(NO_CACHE, "true");
        }
        if let Some(from_source) = &self.from_source {
            lake.env(NO_CACHE, "true")
                .env("LAKE_ARTIFACT_CACHE", "false")
                .env("LAKE_CACHE_DIR", from_source.cache())
                .env(RECORD_OF_TAR, from_source.asked());
        }
        Ok(lake)
    }

    /// Have Lake compile the packages `names` of the workspace from their sources in this
    /// run: the build directory of each is removed (`lake clean`), Lake reads the lakefiles
    /// of the workspace from their sources again and not from what it kept of them compiled
    /// (`-R`), and from here on it is run so that it compiles what a build needs of the
    /// packages ([`Toolchain::lake`]). The compiled files there were in their build
    /// directories, however they came to be there, are then not used. A build in which Lake
    /// would unpack a prebuilt archive fails, and is refused ([`Kind::PrebuiltArchive`]).
    ///
    /// A name that is no package's is the user's to correct ([`Kind::Usage`]); anything else
    /// that keeps Lake from loading the workspace is a failure of the project's build.
    pub fn compile_from_source(&mut self, project: &Path, names: &[String]) -> Result<()> {
        if names.is_empty() {
            return Ok(());
        }
        if let Some(odd) = names.iter().find(|n| n.is_empty() || n.starts_with('-')) {
            return Err(Kind::Usage.of(anyhow!("--from-source: `{odd}` is no name of a package")));
        }
        self.from_source = Some(FromSource::new()?);
        let res = self
            .lake(project)?
            .args(["-R", "clean"])
            .args(names)
            .output()
            .context("cannot run lake")?;
        if !res.status.success() {
            let said = String::from_utf8_lossy(&res.stderr);
            let kind = if said.contains("unknown package") {
                Kind::Usage
            } else {
                Kind::PublicBuild
            };
            return Err(kind.of(anyhow!(
                "--from-source: `lake clean {}` failed: {}",
                names.join(" "),
                said.trim()
            )));
        }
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
        refuse_a_colon("the project's directory", project)?;
        refuse_a_colon("the project's directory", &in_full(project)?)?;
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
            // words are only that a module of the toolchain is not there. So is a manifest that
            // pins another source of a dependency than the lakefile names.
            if let Err(e) = self.refuse_toolchain_entries(project, &roots) {
                if matches!(
                    crate::advice::kind_of(&e),
                    Kind::ToolchainName | Kind::ManifestOutOfDate
                ) {
                    return Err(e);
                }
            }
            if let Err(e) = pinned_packages(project).and_then(|p| p.refuse_another_commit()) {
                if crate::advice::kind_of(&e) == Kind::ManifestOutOfDate {
                    return Err(e);
                }
            }
            // So is an archive that Lake was kept from unpacking.
            if let Some(call) = self
                .from_source
                .as_ref()
                .and_then(FromSource::asked_to_unpack)
            {
                return Err(Kind::PrebuiltArchive.of(anyhow!(
                    "--from-source: Lake was about to unpack a prebuilt archive ({call}), which \
                     a package of the workspace asks for by itself, and a run with \
                     `--from-source` unpacks none (`{command}`; Lake's output is in {})",
                    log.display()
                )));
            }
            let kind = if show_tail {
                Kind::PublicBuild
            } else {
                Kind::ProofBuild
            };
            let mut failed = lake_failed(&command, log, &text, show_tail);
            // Where something else failed than the file itself, it can be a package that
            // Lake, left to itself, would have fetched built: the user is told, after the
            // error, that none was fetched.
            if self.keeps_lake_from_fetching() && !failed_in_the_file_alone(&text, &file.module) {
                failed = anyhow!("{failed}\n{NO_PREBUILT_BUILDS}");
            }
            return Err(kind.of(failed));
        }
        // After the build: Lake has fetched the dependencies by then, at the manifest's
        // revisions, and can itself have put files into a library directory, where it unpacks
        // a prebuilt archive of a package. The workspace is looked at beside the question
        // to Lake.
        let (workspace, built) = std::thread::scope(|scope| {
            // Lake is asked what the project and each package of the manifest require, and
            // the packages it names are held to the manifest, whatever their library
            // directories are.
            let workspace = scope.spawn(|| {
                // First what would keep Lake's list of library directories from being read.
                let pinned = pinned_packages(project)?;
                pinned.refuse_colons()?;
                let (libraries, asked) = std::thread::scope(|beside| {
                    let asked = beside.spawn(|| self.loaded_packages(project, &pinned.listed));
                    let libraries = self.refuse_toolchain_entries(project, &roots);
                    (libraries, asked.join().unwrap())
                });
                let libraries = libraries?;
                let loaded = match asked? {
                    Asked::Required(loaded) => loaded,
                    // The manifest has an entry that Lake does not load: asked again, for
                    // the entries whose packages build where Lake's list says.
                    Asked::NotAPackage(name) => {
                        self.loaded_among(project, &pinned.listed, &libraries, &name)?
                    }
                };
                check_dependencies(project, &libraries, &loaded)
            });
            let built = self.ask_what_was_built(project, file, more, &targets, log, show_tail);
            (workspace.join().unwrap(), built)
        });
        workspace?;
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
    ///
    /// The file's own module is asked about apart from the modules beside it, so that the
    /// list says whether one of those reads it ([`Named::files_besides_the_file`]).
    fn name_what_is_read(&self, project: &Path, built: &[Built]) -> Result<Named> {
        let (file, beside) = built.split_first().context("Lake built nothing")?;
        let mut named = self.named_for(project, std::slice::from_ref(file))?;
        let beside = self.named_for(project, beside)?;
        named.apart = (!beside.modules.contains_key(&file.module)).then(|| file.module.clone());
        named.merge(beside)?;
        Ok(named)
    }

    /// The compiled files an export of the modules of `built` reads.
    fn named_for(&self, project: &Path, built: &[Built]) -> Result<Named> {
        if built.iter().all(|b| !b.setup.is_module) {
            return named_by_setups(project, built);
        }
        // A file of no library, with no `module` header: it need not stay, Lake reads it now.
        let scratch = private_tempdir("pico-lean-")?;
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
    /// compiled in this build was compiled against the toolchain's modules, which is also
    /// what an export reads them from. A module that Lake compiled while such an entry was
    /// there, and finds built now, stays as it was compiled: Lake's record of a module does
    /// not cover the toolchain's modules it imports, so the entry has to go together with
    /// what was compiled beside it.
    ///
    /// Gives the library directories that were looked at.
    fn refuse_toolchain_entries(
        &self,
        project: &Path,
        roots: &BTreeSet<String>,
    ) -> Result<Vec<PathBuf>> {
        let dirs = self.library_dirs(project)?;
        for dir in &dirs {
            if let Some((entry, root)) = claims_a_root(dir, roots) {
                return Err(Kind::ToolchainName.of(anyhow!(
                    "`{}` is in a library directory of the workspace under the root name \
                     `{root}` of the toolchain's own library: Lean reads the toolchain's \
                     `{root}` modules from that directory first",
                    entry.display()
                )));
            }
        }
        Ok(dirs)
    }

    /// The library directories of the packages Lake loads for the workspace, as Lake gives
    /// them to the `lean` that compiles a module (`lake env`, of whose `LEAN_PATH` they are
    /// all but the toolchain's own library): where `lean` looks for a module that Lake names
    /// no file for.
    ///
    /// Lake says here as well where the manifest no longer has what the lakefile names
    /// ([`refuse_an_outdated_manifest`]): it does so whenever it loads the workspace, and this
    /// command runs nothing else whose output could be taken for it.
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
        refuse_an_outdated_manifest(&String::from_utf8_lossy(&res.stderr))?;
        let vars = String::from_utf8_lossy(&res.stdout);
        let path = vars
            .lines()
            .find_map(|line| line.strip_prefix("LEAN_PATH="))
            .context("`lake env` names no LEAN_PATH")?;
        let own = self
            .lib()
            .canonicalize()
            .with_context(|| format!("cannot read `{}`", self.lib().display()))?;
        // Each as Lake prints it, whether or not it is there yet: a package Lake loads is
        // in the list before anything of it is built. Lake prints full paths: an entry
        // that is none is what follows a `:` in the name of a directory.
        let dirs: Vec<PathBuf> = std::env::split_paths(path).collect();
        if let Some(cut) = dirs.iter().find(|dir| !dir.is_absolute()) {
            return Err(Kind::Usage.of(anyhow!(
                "Lake's list of the library directories of the workspace has the entry `{}`, \
                 which is no full path: a directory of a package has a `:` in it, where the \
                 list parts its entries, so neither `lean` nor pico-lean can read the list. \
                 Give the build and library directories of the packages names without `:`",
                cut.display()
            )));
        }
        Ok(dirs
            .into_iter()
            .filter(|dir| dir.canonicalize().map_or(true, |dir| dir != own))
            .collect())
    }

    /// What the project and the packages `asked` for require, as Lake has it: `lake query
    /// @:deps @<name>:deps …`, the names as the manifest spells them, which Lake reads back
    /// as it wrote them. Lake looks a name up in the list of the packages it loaded: a name
    /// that is no package of the workspace fails the query, which names it; a name Lake has
    /// a package for answers with the packages that one requires. The answer does not
    /// depend on the order in which the packages require one another, as Lake's list of all
    /// the packages the project depends on does (`@:transDeps` leaves out the requirements
    /// of a package that was required by one loaded after it, and fails where two packages
    /// require each other).
    fn ask_what_is_required(&self, project: &Path, asked: &[&str]) -> Result<Asked> {
        let specs: Vec<String> = std::iter::once("@:deps".to_string())
            .chain(asked.iter().map(|name| format!("@{name}:deps")))
            .collect();
        let command = format!("lake query --json {}", specs.join(" "));
        let res = self
            .lake(project)?
            .args(["query", "--json"])
            .args(&specs)
            .output()
            .context("cannot run lake")?;
        if res.status.success() {
            let required = packages_in(&String::from_utf8_lossy(&res.stdout), specs.len())
                .with_context(|| {
                    format!("`{command}` did not answer with what each package requires")
                })?;
            return Ok(Asked::Required(required));
        }
        let stderr = String::from_utf8_lossy(&res.stderr);
        match unknown_package(&stderr).and_then(|named| asked_as(asked, named)) {
            Some(entry) => Ok(Asked::NotAPackage(entry.to_string())),
            None => bail!("`{command}` failed: {}", stderr.trim()),
        }
    }

    /// The packages Lake loads for the workspace besides the project's own, `listed` being
    /// the entries of the manifest: Lake is asked what the project and each entry require
    /// ([`Toolchain::ask_what_is_required`]). Every package but the project is required by
    /// the project or by a package that is loaded, so the names of the answer are the
    /// packages Lake loads. Where an entry is no package of the workspace, Lake says so
    /// and names it ([`Asked::NotAPackage`]): the question has then to be asked again
    /// ([`Toolchain::loaded_among`]).
    fn loaded_packages(&self, project: &Path, listed: &[Listed]) -> Result<Asked> {
        let all: Vec<&str> = listed.iter().filter_map(Listed::to_ask).collect();
        self.ask_what_is_required(project, &all)
    }

    /// [`Toolchain::loaded_packages`] where the manifest has an entry, `not_a_package`, that
    /// Lake does not load ([`loaded_by_asking`], with Lake to ask).
    fn loaded_among(
        &self,
        project: &Path,
        listed: &[Listed],
        libraries: &[PathBuf],
        not_a_package: &str,
    ) -> Result<BTreeSet<String>> {
        loaded_by_asking(listed, libraries, not_a_package, |asked| {
            self.ask_what_is_required(project, asked)
        })
    }

    /// `leanexport` or `lean`, to read the modules of `dir` and the toolchain's own and no
    /// other: `LEAN_PATH` is `dir` alone, and the toolchain's library is this toolchain's,
    /// whatever `LEAN_SYSROOT` says.
    fn reader(&self, tool: &str, project: &Path, dir: &ModuleDir) -> Result<Command> {
        // One directory: a path that would be read as two is refused.
        let lean_path = std::env::join_paths([dir.path()]).with_context(|| {
            format!(
                "`{}` cannot be the search path of `{tool}`",
                dir.path().display()
            )
        })?;
        let mut cmd = Command::new(self.bin.join(tool));
        cmd.current_dir(project)
            .env("PATH", self.path_env()?)
            .env("LEAN_PATH", lean_path)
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
pub(crate) fn in_the_log(e: anyhow::Error, of: &str, log: &Path) -> anyhow::Error {
    let kind = crate::advice::kind_of(&e);
    let said = match std::fs::write(log, format!("{e:#}\n")) {
        Ok(()) => anyhow!(
            "the compiled modules that {of} reads could not be taken from Lake's list of \
             them; details in {} (private: they can name a module of your proof)",
            log.display()
        ),
        Err(w) => anyhow!(
            "the compiled modules that {of} reads could not be taken from Lake's list of \
             them, and the details could not be written to {}: {w}",
            log.display()
        ),
    };
    kind.of(said)
}

/// Refuse a `:` in `path`, which is `what`. Lake joins the library directories of the
/// packages it loads into one list, in which a `:` parts the entries: a directory with a
/// `:` in its path is cut in two there, for `lean` and for whoever reads the list.
fn refuse_a_colon(what: &str, path: impl AsRef<std::ffi::OsStr>) -> Result<()> {
    let path = path.as_ref().to_string_lossy();
    if path.contains(':') {
        return Err(Kind::Usage.of(anyhow!(
            "{what} `{path}` has a `:` in it: Lake joins the library directories of the \
             packages it loads into one list, in which a `:` parts the entries, so neither \
             `lean` nor pico-lean can read the list. Use a directory and package names \
             without `:`"
        )));
    }
    Ok(())
}

/// What Lake answers when it is asked what the project and some packages require
/// ([`Toolchain::ask_what_is_required`]).
#[derive(Debug, PartialEq, Eq)]
enum Asked {
    /// The packages they require, by the names the directories of the checkouts have.
    Required(BTreeSet<String>),
    /// A name that was asked for and is no package of the workspace.
    NotAPackage(String),
}

/// The one of the names `asked` for that Lake means by `named`, in the words of its error:
/// the name as it was asked for, or else as Lake reads it, without the marks around a
/// component.
fn asked_as<'a>(asked: &[&'a str], named: &str) -> Option<&'a str> {
    let as_asked = asked.iter().copied().find(|entry| *entry == named);
    as_asked.or_else(|| {
        let named = unquoted(named);
        asked.iter().copied().find(|entry| unquoted(entry) == named)
    })
}

/// The packages Lake loads besides the project's own, where the manifest has an entry,
/// `not_a_package`, that Lake does not load; `ask` is the question to Lake
/// ([`Toolchain::ask_what_is_required`]). Such a manifest tends to have several such
/// entries, and Lake names one for each question. So the question is asked again for the
/// entries only whose directory one of `libraries`, Lake's library directories, begins
/// with: those are the packages Lake loads, but for one whose lakefile builds outside its
/// directory. Such a one is named by the package that requires it, and is then asked for in
/// a further question, as is every entry that an answer names and that was not asked for.
///
/// An entry that was asked for and is no package after all is dropped, one for each
/// question, and is not asked for again, whatever names it: an answer gives a package by
/// the name its directory has, and another entry of the manifest can have that name under
/// another spelling. The name stays in what is returned, so the package is held to the
/// manifest all the same. Every question asks for an entry more or for one less that is
/// never asked for again, so the questions end.
fn loaded_by_asking(
    listed: &[Listed],
    libraries: &[PathBuf],
    not_a_package: &str,
    mut ask: impl FnMut(&[&str]) -> Result<Asked>,
) -> Result<BTreeSet<String>> {
    let mut dropped = BTreeSet::from([not_a_package.to_string()]);
    let mut asked: Vec<&str> = listed
        .iter()
        .filter(|entry| begins_a_library(&entry.dir, libraries))
        .filter_map(Listed::to_ask)
        .filter(|name| !dropped.contains(*name))
        .collect();
    loop {
        match ask(&asked)? {
            Asked::Required(loaded) => {
                let further: Vec<&str> = listed
                    .iter()
                    .filter(|entry| loaded.contains(&entry.name))
                    .filter_map(Listed::to_ask)
                    .filter(|name| !asked.contains(name) && !dropped.contains(*name))
                    .collect();
                if further.is_empty() {
                    return Ok(loaded);
                }
                asked.extend(further);
            }
            Asked::NotAPackage(name) => {
                asked.retain(|entry| *entry != name);
                dropped.insert(name);
            }
        }
    }
}

/// Whether one of `libraries`, the library directories Lake compiles against, begins with
/// `dir`, the directory of a package, as it is written or as it resolves, whatever follows.
fn begins_a_library(dir: &Path, libraries: &[PathBuf]) -> bool {
    let resolved = dir.canonicalize().ok();
    libraries.iter().any(|library| {
        library.starts_with(dir)
            || resolved
                .as_deref()
                .is_some_and(|dir| library.starts_with(dir))
    })
}

/// The names in Lake's answer to `count` questions for the packages a package requires: for
/// each question a JSON list, in which a package is the name it is required under followed
/// by its place among the packages Lake loaded (`library.1`, `«doc-gen4».2`). The names are
/// given as the directories of the checkouts have them ([`unquoted`]). The package at place
/// 0 is the project itself, which a dependency can require back, and is left out.
fn packages_in(answer: &str, count: usize) -> Result<BTreeSet<String>> {
    let lists = serde_json::Deserializer::from_str(answer).into_iter::<Vec<String>>();
    let lists = lists.collect::<std::result::Result<Vec<_>, _>>()?;
    ensure!(
        lists.len() == count,
        "{} answer(s) to {count} question(s)",
        lists.len()
    );
    lists
        .iter()
        .flatten()
        .map(|key| {
            let (name, place) = key
                .rsplit_once('.')
                .context("a package without its place")?;
            ensure!(
                !name.is_empty() && !place.is_empty() && place.bytes().all(|b| b.is_ascii_digit()),
                "`{key}` is no package with its place"
            );
            Ok((place != "0").then(|| unquoted(name)))
        })
        .filter_map(Result::transpose)
        .collect()
}

/// The name in Lake's words that it has no package of a name (`` unknown package `…` ``).
fn unknown_package(error: &str) -> Option<&str> {
    let (_, rest) = error.split_once("unknown package `")?;
    rest.split_once('`').map(|(name, _)| name)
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
    /// Of a `git` entry: the revision as the lakefile that requires the package writes it.
    #[serde(rename = "inputRev", default)]
    input_rev: Option<String>,
    /// Of a `path` entry: the package's directory.
    #[serde(default)]
    dir: Option<String>,
    /// Of a `path` entry: Lake copies the directory into the directory of the checkouts,
    /// and builds the copy.
    #[serde(default)]
    copy: bool,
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
    /// The revision that was asked for, as the manifest repeats it: a tag, a branch or a commit.
    input_rev: Option<String>,
}

/// What `lake-manifest.json` says of the packages the project depends on.
#[derive(Debug, Default, PartialEq, Eq)]
struct Pinned {
    /// Where Lake checks the git dependencies out.
    packages_dir: PathBuf,
    git: Vec<GitDependency>,
    /// The directories of the `path` dependencies, as Lake builds them: directories of the
    /// user's own, whose content no commit pins. One that the manifest has Lake copy is the
    /// copy.
    paths: Vec<PathBuf>,
    /// The names of the `path` dependencies.
    path_names: Vec<String>,
    /// Every entry, as the manifest spells its name, with the directory of its package.
    listed: Vec<Listed>,
}

/// An entry of the manifest: its name as the manifest spells it (`«doc-gen4»`), which is how
/// Lake reads it back, and as the directory has it (`doc-gen4`, [`unquoted`]); and the
/// directory of the package, where Lake has it or would.
#[derive(Debug, PartialEq, Eq)]
struct Listed {
    spelled: String,
    name: String,
    dir: PathBuf,
}

impl Listed {
    /// The name to ask Lake for the package by. A name with a `/` in it is not asked for:
    /// Lake reads a `/` in a target as the end of the package's name. Such a package is
    /// named by the one that requires it.
    fn to_ask(&self) -> Option<&str> {
        (!self.spelled.is_empty() && !self.spelled.contains('/')).then_some(&*self.spelled)
    }
}

impl Pinned {
    /// Refuse a `:` in what Lake joins into its list of library directories
    /// ([`refuse_a_colon`]): the directory of the checkouts, the name of a package, which
    /// is the name of its checkout, and the directory of a `path` dependency.
    fn refuse_colons(&self) -> Result<()> {
        refuse_a_colon("the directory of the packages", &self.packages_dir)?;
        if let Ok(resolved) = self.packages_dir.canonicalize() {
            refuse_a_colon("the directory of the packages", &resolved)?;
        }
        let names = self.git.iter().map(|dep| &dep.name).chain(&self.path_names);
        for name in names {
            refuse_a_colon("the name of the package", name)?;
        }
        for dir in &self.paths {
            refuse_a_colon("the directory of the `path` dependency", dir)?;
        }
        Ok(())
    }

    /// Refuse an entry that pins another commit than the one it says was asked for by its full
    /// id. Lake compares the lakefile with what was asked for (`inputRev`) and builds the
    /// commit that is pinned (`rev`), so nothing else would tell the two apart. Lake itself
    /// pins the commit that is checked out for the id: the same, or, where the id is that of a
    /// tag, the commit the tag is of, which the checkout is asked for. What a tag or a branch
    /// stood for when the manifest was written cannot be told from it.
    fn refuse_another_commit(&self) -> Result<()> {
        for dep in &self.git {
            let (Some(rev), Some(asked)) = (&dep.rev, &dep.input_rev) else {
                continue;
            };
            let full_id = asked.len() == 40 && asked.bytes().all(|b| b.is_ascii_hexdigit());
            if !full_id || asked.eq_ignore_ascii_case(rev) {
                continue;
            }
            let commit = format!("{asked}^{{commit}}");
            let stands_for = git(
                &dep.checkout,
                &["rev-parse", "--verify", "--end-of-options", &commit],
            );
            if stands_for.is_ok_and(|id| {
                String::from_utf8_lossy(&id)
                    .trim()
                    .eq_ignore_ascii_case(rev)
            }) {
                continue;
            }
            return Err(Kind::ManifestOutOfDate.of(anyhow!(
                "`lake-manifest.json` pins the dependency `{}` to the commit `{rev}`, and has \
                 `{asked}` as the revision that was asked for: Lake builds the first. Find out \
                 which of the two was agreed on; `lake update {}` has Lake write the entry from \
                 the lakefile, and what it then pins has to be read",
                dep.name,
                dep.name
            )));
        }
        Ok(())
    }

    /// Whether the manifest has an entry for a package of the name.
    fn lists(&self, name: &str) -> bool {
        self.git.iter().any(|dep| dep.name == name) || self.path_names.iter().any(|n| n == name)
    }
}

/// Refuse a workspace whose manifest pins another source of a dependency than the lakefile
/// names, by what Lake says as it loads it, `said`: `manifest out of date: git revision of
/// dependency 'dev' changed; ...`. Lake warns of it and then builds what the manifest pins, so
/// whoever reads the lakefile takes the statement to be about other sources than it is.
///
/// Lake compares, for what the lakefile itself requires with `git` or with `path`, which of the
/// two it is, and for `git` the URL and the revision as the lakefile writes it, which the
/// manifest repeats as `inputRev`. It does not compare the commit it builds, `rev`
/// ([`Pinned::refuse_another_commit`] does where a commit was asked for), nor `subDir`, nor
/// anything of a package that is required by its name in the package index or by a dependency.
fn refuse_an_outdated_manifest(said: &str) -> Result<()> {
    let outdated: Vec<(&str, &str)> = said
        .lines()
        .filter_map(|line| {
            let (_, what) = line.split_once("manifest out of date: ")?;
            let (what, dependency) = what.split_once(" of dependency '")?;
            Some((dependency.rsplit_once("' changed")?.0, what))
        })
        .collect();
    let Some(&(first, _)) = outdated.first() else {
        return Ok(());
    };
    let differs = |name: &str| {
        let what: Vec<&str> = outdated
            .iter()
            .filter(|(dependency, _)| *dependency == name)
            .map(|(_, what)| *what)
            .collect();
        what.join(" and ")
    };
    let mut others: Vec<&str> = Vec::new();
    for &(name, _) in &outdated {
        if name != first && !others.contains(&name) {
            others.push(name);
        }
    }
    Err(Kind::ManifestOutOfDate.of(anyhow!(
        "the lakefile and `lake-manifest.json` name different sources for the dependency `{}` \
         (another {}){}: Lake builds what the manifest pins, whatever the lakefile says. Find \
         out which of the two was agreed on; `lake update {first}` has the manifest follow the \
         lakefile, and what it then pins has to be read",
        unquoted(first),
        differs(first),
        others
            .iter()
            .map(|name| format!(", and for `{}` (another {})", unquoted(name), differs(name)))
            .collect::<String>(),
    )))
}

/// The name of a package as Lake names its directory. The manifest has the name as Lean
/// prints it, with a component that is no identifier between `«` and `»` (`«doc-gen4»`);
/// the directory has the name without them.
fn unquoted(name: &str) -> String {
    name.chars().filter(|c| !matches!(c, '«' | '»')).collect()
}

/// The project's dependencies, as `lake-manifest.json` lists them.
fn pinned_packages(project: &Path) -> Result<Pinned> {
    let path = project.join("lake-manifest.json");
    if !path.is_file() {
        return parse_manifest(project, "{}");
    }
    parse_manifest(project, &std::fs::read_to_string(&path)?)
}

fn parse_manifest(project: &Path, text: &str) -> Result<Pinned> {
    let m: Manifest = serde_json::from_str(text).context("lake-manifest.json")?;
    let mut pinned = Pinned {
        packages_dir: project.join(m.packages_dir.as_deref().unwrap_or(".lake/packages")),
        ..Pinned::default()
    };
    for p in m.packages {
        let name = unquoted(&p.name);
        let dir = if p.kind != "path" || p.copy {
            pinned.packages_dir.join(&name)
        } else {
            project.join(p.dir.as_deref().unwrap_or(&name))
        };
        pinned.listed.push(Listed {
            spelled: p.name,
            name: name.clone(),
            dir: dir.clone(),
        });
        if p.kind == "path" {
            pinned.paths.push(dir);
            pinned.path_names.push(name);
        } else {
            pinned.git.push(GitDependency {
                checkout: dir,
                name,
                rev: p.rev,
                input_rev: p.input_rev,
            });
        }
    }
    Ok(pinned)
}

/// Whether the library directory `library`, as Lake prints it, is in the directory `dir`.
/// Lake prints the directory of a package as it resolved it, followed by where the package
/// builds; so the library is in `dir` if its path goes through `dir`, as written or as
/// resolved, and does not leave it again, or if the two resolve to places one of which is
/// in the other. A package whose `.lake` is a link to another disk is in its directory by
/// the path, and not by where the path leads.
fn lies_in(library: &Path, dir: &Path) -> bool {
    let through = |dir: &Path| {
        library.strip_prefix(dir).is_ok_and(|rest| {
            !rest
                .components()
                .any(|c| c == std::path::Component::ParentDir)
        })
    };
    let resolved = dir.canonicalize().ok();
    through(dir)
        || resolved.as_deref().is_some_and(through)
        || match (library.canonicalize(), &resolved) {
            (Ok(library), Some(dir)) => library.starts_with(dir),
            _ => false,
        }
}

/// The packages of the workspace that [`check_dependencies`] has looked at, and the
/// directories of the user's own.
#[derive(Debug, Default)]
struct Checked {
    packages_dir: PathBuf,
    /// The checkouts of the git dependencies that were held to their repositories.
    checkouts: Vec<PathBuf>,
    paths: Vec<PathBuf>,
}

impl Checked {
    /// Require every directory of `libraries`, the library directories Lake compiles the
    /// workspace against, to be of a package that the manifest accounts for: in a checkout
    /// that was held to its repository, in a `path` dependency, or in the project itself
    /// outside the directory of the checkouts ([`lies_in`]). Lake can be told of a package
    /// in other ways than by the manifest, and a directory that was computed wrongly here
    /// would leave a package unchecked: either way the package's files are not the pinned
    /// ones, and nothing has looked at them.
    fn require_the_libraries(&self, project: &Path, libraries: &[PathBuf]) -> Result<()> {
        let within = |library: &Path, of: &[PathBuf]| of.iter().any(|dir| lies_in(library, dir));
        for library in libraries {
            // A directory that is not there holds nothing.
            if library.canonicalize().is_err() {
                continue;
            }
            let own = lies_in(library, project)
                && !within(library, std::slice::from_ref(&self.packages_dir));
            if !(own || within(library, &self.checkouts) || within(library, &self.paths)) {
                return Err(Kind::UnpinnedPackage.of(anyhow!(
                    "the library directory `{}` is of no package that `lake-manifest.json` \
                     pins: it is not in the project itself, not in a `path` dependency of \
                     the manifest, and not in the checkout of a git dependency of the \
                     manifest. Lake compiles the workspace against it all the same",
                    library.display()
                )));
            }
        }
        Ok(())
    }
}

/// Hold the workspace to what `lake-manifest.json` pins. `loaded` are the packages Lake
/// loads besides the project's own ([`Toolchain::loaded_packages`]), and `libraries` are the
/// library directories of the packages it loads ([`Toolchain::library_dirs`]). No file of
/// Lake's replaces an entry of the manifest ([`refuse_package_overrides`]); the project's
/// own repository carries no compiled files ([`refuse_compiled_files_of_the_project`]);
/// nothing that Lake joins into its list of library directories has a `:` in it
/// ([`Pinned::refuse_colons`]); an entry that says a commit was asked for pins that commit
/// ([`Pinned::refuse_another_commit`]); every package Lake loads has its entry in the manifest, and
/// Lake's list has one library directory for each of them and for the project; each git
/// dependency that Lake loads is its repository at the pinned commit: one whose repository
/// carries compiled files is refused, and one whose checkout is not what the repository has
/// at the revision the manifest pins; and every library directory is of a package that was
/// looked at ([`Checked::require_the_libraries`]). A `path` dependency is a directory of the
/// user's own, and is taken as it is.
///
/// A git dependency of the manifest is held to its repository if the project or a package
/// that Lake has loaded requires it, or if a library directory of Lake's list begins with
/// its checkout, as the manifest has the checkout or as it resolves, whatever follows
/// ([`begins_a_library`]). The first is Lake's word and does not go by where a package
/// builds, which its lakefile chooses; the second does not go by a name. A git dependency
/// of the manifest for which neither holds is passed over, whether or not a checkout of it
/// is there: no package that Lake has loaded requires it, and no library directory is in
/// its checkout.
fn check_dependencies(
    project: &Path,
    libraries: &[PathBuf],
    loaded: &BTreeSet<String>,
) -> Result<()> {
    refuse_package_overrides(project)?;
    refuse_compiled_files_of_the_project(project)?;
    let pinned = pinned_packages(project)?;
    pinned.refuse_colons()?;
    pinned.refuse_another_commit()?;
    for name in loaded {
        refuse_a_colon("the name of the package", name)?;
        if !pinned.lists(name) {
            return Err(Kind::UnpinnedPackage.of(anyhow!(
                "the package `{name}` is not the one `lake-manifest.json` pins: Lake loads \
                 a package of that name for the workspace, and the manifest has no entry \
                 for it"
            )));
        }
    }
    // Lake's list has one library directory for each package it loads, the project's own
    // among them. With another number, a package is loaded that no package asked about
    // requires (one required only by a package that was not asked for), or the list is not
    // read as Lake wrote it (a directory with a `:` in it that is cut into two full paths).
    if libraries.len() != loaded.len() + 1 {
        // What a package with a `/` in its name requires is not known.
        let not_asked = match pinned.listed.iter().find(|entry| entry.to_ask().is_none()) {
            Some(entry) => format!(
                ". Lake cannot be asked what the package `{}` requires, for the `/` in its \
                 name: what only that package requires is not counted. Give the package a \
                 name without a `/`",
                entry.name
            ),
            None => String::new(),
        };
        return Err(Kind::UnpinnedPackage.of(anyhow!(
            "the library directories of the workspace are not those of the packages \
             `lake-manifest.json` pins: Lake compiles the workspace against {} of them \
             besides the toolchain's, one for each package it loads, and what it says of \
             the manifest's packages makes the project and {} other package(s){not_asked}",
            libraries.len(),
            loaded.len()
        )));
    }
    let loaded: Vec<&GitDependency> = pinned
        .git
        .iter()
        .filter(|dep| loaded.contains(&dep.name) || begins_a_library(&dep.checkout, libraries))
        .collect();
    // A workspace over Mathlib has a dozen of them: each is asked on a thread of its own,
    // and the first that is refused, in the manifest's order, is the one that is named.
    let checked: Vec<Result<()>> = std::thread::scope(|scope| {
        let asked: Vec<_> = loaded
            .iter()
            .map(|dep| {
                scope.spawn(move || {
                    require_own_repository(&dep.name, &dep.checkout)?;
                    let tracked = tracked_files(&dep.checkout)?;
                    let whose = format!("the dependency `{}`", dep.name);
                    refuse_tracked_compiled_files(&whose, &dep.checkout, &tracked)?;
                    refuse_marked_files(&dep.name, &dep.checkout, &tracked)?;
                    refuse_local_changes(&dep.name, &dep.checkout, dep.rev.as_deref())
                })
            })
            .collect();
        asked.into_iter().map(|job| job.join().unwrap()).collect()
    });
    checked.into_iter().collect::<Result<()>>()?;
    Checked {
        checkouts: loaded.iter().map(|dep| dep.checkout.clone()).collect(),
        packages_dir: pinned.packages_dir,
        paths: pinned.paths,
    }
    .require_the_libraries(project, libraries)
}

/// Lake's file of package entries that replace those of the manifest, in the project.
const PACKAGE_OVERRIDES: &str = ".lake/package-overrides.json";

/// Refuse a project in which Lake's own file of overrides replaces an entry of the manifest:
/// Lake then loads the package from where that file says, a directory for instance, and the
/// manifest, which is what its reader sees pinned, no longer says what is compiled.
fn refuse_package_overrides(project: &Path) -> Result<()> {
    let file = project.join(PACKAGE_OVERRIDES);
    let Ok(text) = std::fs::read_to_string(&file) else {
        return Ok(());
    };
    let overrides: Manifest =
        serde_json::from_str(&text).with_context(|| format!("cannot read `{}`", file.display()))?;
    let Some(first) = overrides.packages.first() else {
        return Ok(());
    };
    Err(Kind::UnpinnedPackage.of(anyhow!(
        "the package `{}` is not the one `lake-manifest.json` pins: `{}` replaces the \
         manifest's entry for it{}",
        unquoted(&first.name),
        file.display(),
        match overrides.packages.len() {
            1 => String::new(),
            n => format!(", and for {} more", n - 1),
        }
    )))
}

/// `git <args>` in `dir`, for the repository that `dir` is in and as git itself would answer:
/// no variable of the environment names another repository or changes what a path means, no
/// replacement ref of the repository puts another object in the place of the one asked about,
/// and git's words are in English.
fn git_command(dir: &Path, args: &[&str]) -> Command {
    let mut git = Command::new("git");
    git.arg("-C").arg(dir).arg("--no-optional-locks").args(args);
    for variable in [
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_COMMON_DIR",
        "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_NAMESPACE",
        "GIT_LITERAL_PATHSPECS",
        "GIT_GLOB_PATHSPECS",
        "GIT_NOGLOB_PATHSPECS",
        "GIT_ICASE_PATHSPECS",
    ] {
        git.env_remove(variable);
    }
    git.env("LC_ALL", "C").env("GIT_NO_REPLACE_OBJECTS", "1");
    git
}

/// The standard output of `git <args>` in `dir` ([`git_command`]).
fn git(dir: &Path, args: &[&str]) -> Result<Vec<u8>> {
    let out = git_command(dir, args)
        .output()
        .context("cannot run `git`")?;
    ensure!(
        out.status.success(),
        "`git {}` failed in `{}`: {}",
        args.join(" "),
        dir.display(),
        String::from_utf8_lossy(&out.stderr).trim()
    );
    Ok(out.stdout)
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
    let top = git(checkout, &["rev-parse", "--show-toplevel"]).with_context(|| {
        format!(
            "the dependency `{name}` is a git dependency in `lake-manifest.json`, and git does \
             not answer for `{}` as a repository",
            checkout.display()
        )
    })?;
    let top = PathBuf::from(String::from_utf8_lossy(&top).trim_end_matches(['\r', '\n']));
    ensure!(
        same_file(&top, checkout),
        "the dependency `{name}` is a git dependency in `lake-manifest.json`, and `{}` is not \
         the checkout of a git repository of its own (it is inside `{}`): remove the \
         directory, and Lake fetches the dependency again",
        checkout.display(),
        top.display()
    );
    Ok(())
}

/// A file that a repository tracks, with the mark git has for it in its index.
#[derive(Debug, PartialEq, Eq)]
struct Tracked {
    /// As `git ls-files -v` prints it: `H` for a file as git knows it, `S` for one that git
    /// skips in the work tree, and a small letter for one that git assumes unchanged.
    mark: u8,
    path: String,
}

/// The files the repository tracks under `dir`, by their paths from `dir`.
fn tracked_files(dir: &Path) -> Result<Vec<Tracked>> {
    Ok(tracked_in(&git(dir, &["ls-files", "-v", "-z"])?))
}

/// The entries of `git ls-files -v -z`: `<mark> <path>`, each ended by a NUL.
fn tracked_in(list: &[u8]) -> Vec<Tracked> {
    list.split(|b| *b == 0)
        .filter(|entry| entry.len() > 2)
        .map(|entry| Tracked {
            mark: entry[0],
            path: String::from_utf8_lossy(&entry[2..]).into_owned(),
        })
        .collect()
}

/// Whether `path` is one that a repository must not track: anything in the directory Lake
/// builds into (`.lake`, at any depth), and wherever a lakefile puts that directory, a
/// compiled module (`.olean`, and the further parts `.olean.*`) and an archive of a module's
/// compiled files (`.ltar`, which Lake unpacks in place of compiling). Whatever the case of
/// the letters: a file system that ignores it puts `.LAKE` where `.lake` is.
///
/// Lake's records of a build (`.trace`) are not among them: a record alone compiles
/// nothing, Lake needs the files or an archive beside it, and a package can keep the record
/// of a step of its build that is no Lean module in its repository.
fn is_compiled_path(path: &str) -> bool {
    let path = path.to_lowercase();
    let name = path.rsplit('/').next().unwrap_or(&path);
    path.split('/').any(|component| component == ".lake")
        || name.ends_with(".olean")
        || name.ends_with(".ltar")
        || name.contains(".olean.")
}

/// Refuse a repository, `whose` in a message's words and checked out in `checkout`, that
/// carries compiled files. Lake takes a compiled module that it finds in a package's build
/// directory with a matching record of its build for what the package's sources compile
/// to, and compiles nothing; a repository that tracks such files puts them there with the
/// checkout.
fn refuse_tracked_compiled_files(whose: &str, checkout: &Path, tracked: &[Tracked]) -> Result<()> {
    let compiled: Vec<String> = tracked
        .iter()
        .filter(|file| is_compiled_path(&file.path))
        .map(|file| file.path.clone())
        .collect();
    if compiled.is_empty() {
        return Ok(());
    }
    Err(Kind::CompiledInRepository.of(anyhow!(
        "{whose} carries compiled files in its repository: it tracks {} (in `{}`). Files \
         that come with a repository are not what Lake compiled from the sources, and Lake \
         would use them as if they were",
        first_of(&compiled),
        checkout.display()
    )))
}

/// Refuse the project itself if it is in a git repository that tracks compiled files under
/// the project's directory: a clone of the project then comes with them, and Lake takes
/// them for what the project's sources compile to. A project that is in no repository, or
/// where there is no `git`, is a directory of the user's own and is taken as it is.
fn refuse_compiled_files_of_the_project(project: &Path) -> Result<()> {
    let inside = match git_command(project, &["rev-parse", "--is-inside-work-tree"]).output() {
        Ok(inside) => inside,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e).context("cannot run `git`"),
    };
    if !inside.status.success() {
        let said = String::from_utf8_lossy(&inside.stderr);
        if said.contains("not a git repository") {
            return Ok(());
        }
        bail!(
            "git does not answer for the project's directory `{}`, which is in a git \
             repository whose tracked files are looked at for compiled ones: {}. Have git \
             answer there: where the repository is another user's, git's words above name \
             the setting that says it is safe to read",
            project.display(),
            said.trim()
        );
    }
    if String::from_utf8_lossy(&inside.stdout).trim() != "true" {
        return Ok(());
    }
    refuse_tracked_compiled_files("the project", project, &tracked_files(project)?)
}

/// Refuse the git dependency `name` if git is told not to compare a file of its checkout
/// with what the repository has (`git update-index --assume-unchanged` or
/// `--skip-worktree`, or a sparse checkout): a change of such a file is one that
/// [`refuse_local_changes`] would not be told of.
fn refuse_marked_files(name: &str, checkout: &Path, tracked: &[Tracked]) -> Result<()> {
    let marked: Vec<String> = tracked
        .iter()
        .filter(|file| file.mark.is_ascii_lowercase() || file.mark == b'S')
        .map(|file| file.path.clone())
        .collect();
    if marked.is_empty() {
        return Ok(());
    }
    Err(Kind::DependencyChanged.of(anyhow!(
        "the dependency `{name}` has local changes that git is told not to look for: {} is \
         marked as unchanged or as skipped in the index of its checkout (in `{}`)",
        first_of(&marked),
        checkout.display()
    )))
}

/// Refuse the git dependency `name` if its checkout is not what its repository has at `rev`,
/// the commit the manifest pins: it is at another commit, a file the repository tracks is
/// changed, or a file is there that git neither tracks nor ignores. Lake builds a checkout
/// as it finds it, so the sources that are compiled would not be the pinned ones.
///
/// The question is put so that the user's settings do not change the answer: files that are
/// not tracked are listed whatever `status.showUntrackedFiles` says.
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
    let status = git(
        checkout,
        &[
            "status",
            "--porcelain=v1",
            "-z",
            "--untracked-files=normal",
            "--no-renames",
        ],
    )?;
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
/// tracked nor ignored. Not among them are two kinds of files that git does not track:
/// what is under a directory `.lake`, Lake's own output, which a repository without a
/// `.gitignore` shows as untracked; and a `.DS_Store`, which a file manager leaves in a
/// directory it has shown. Any other state of a file under `.lake` is a change: a file
/// there that the repository tracks, or that was taken out of its index, is not Lake's.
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
        let untracked = state.starts_with(b"??");
        let lakes = Path::new(&path)
            .components()
            .any(|c| c.as_os_str() == ".lake");
        let finders = Path::new(&path)
            .file_name()
            .is_some_and(|n| n == ".DS_Store");
        if !(untracked && (lakes || finders)) {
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
            said.starts_with(
                "the compiled modules that `MyProof.lean` reads could not be taken from Lake's \
                 list of them; details in "
            ) && said.contains(&log.display().to_string()),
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
            from_source: None,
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

    /// Write the program `text` to `path`, for a test that runs it, by a child process. A
    /// file this process wrote itself is still open for writing in a child that another test
    /// started meanwhile, until that child runs its own program, and a file that is open for
    /// writing cannot be run.
    fn write_program(path: &Path, text: &str) {
        use std::io::Write;
        let mut sh = Command::new("sh")
            .args(["-c", "cat > \"$0\" && chmod 755 \"$0\""])
            .arg(path)
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        sh.stdin.take().unwrap().write_all(text.as_bytes()).unwrap();
        assert!(sh.wait().unwrap().success());
    }

    #[test]
    fn from_source_takes_package_names_and_has_lake_compile_locally() {
        let dir = tempfile::tempdir().unwrap();
        let mut tc = Toolchain {
            bin: dir.path().join("bin"),
            version: String::new(),
            from_source: None,
        };
        let only_from_source = ["LAKE_ARTIFACT_CACHE", "LAKE_CACHE_DIR", RECORD_OF_TAR];
        // No package named: nothing is run, and Lake is run as it always is: it fetches no
        // prebuilt build of a package by itself, unless the user has set the variable.
        tc.compile_from_source(dir.path(), &[]).unwrap();
        let env = env_of(&tc.lake(dir.path()).unwrap());
        assert_eq!(env["LAKE_RESTORE_ARTIFACTS"].as_deref(), Some("true"));
        assert!(only_from_source.iter().all(|name| !env.contains_key(*name)));
        if the_user_chose_for_lake() {
            assert!(!env.contains_key(NO_CACHE) && !tc.keeps_lake_from_fetching());
        } else {
            assert_eq!(env[NO_CACHE].as_deref(), Some("true"));
            assert!(tc.keeps_lake_from_fetching());
        }
        assert!(!NO_PREBUILT_BUILDS.contains('\n') && NO_PREBUILT_BUILDS.starts_with("note: "));
        // What is no name of a package is refused before Lake is run, as the user's to
        // correct.
        for odd in ["", "-x", "--no-build"] {
            let names = ["library".to_string(), odd.to_string()];
            let e = tc.compile_from_source(dir.path(), &names).unwrap_err();
            assert!(e.to_string().starts_with("--from-source: `"), "{e}");
            assert_eq!(crate::advice::kind_of(&e), Kind::Usage);
            assert!(tc.from_source.is_none());
        }
        // Asked for: no download of a prebuilt package, an artifact cache that is off and
        // empty, and first on `PATH` a `tar` that unpacks nothing. Here the `tar` is a link
        // to a program that does what this one does under that name.
        let stand_in = dir.path().join("stand-in");
        write_program(
            &stand_in,
            &format!(
                "#!/bin/sh\nprintf '%s\\n' \"in $PWD: tar $*\" >> \"${RECORD_OF_TAR}\"\nexit 1\n"
            ),
        );
        use std::os::unix::fs::PermissionsExt;
        tc.from_source = Some(FromSource::with_tar(&stand_in).unwrap());
        let given = tc.from_source.as_ref().unwrap();
        let env = env_of(&tc.lake(dir.path()).unwrap());
        assert_eq!(env["LAKE_RESTORE_ARTIFACTS"].as_deref(), Some("true"));
        assert_eq!(env["LAKE_NO_CACHE"].as_deref(), Some("true"));
        assert!(!tc.keeps_lake_from_fetching());
        assert_eq!(env["LAKE_ARTIFACT_CACHE"].as_deref(), Some("false"));
        assert_eq!(
            env["LAKE_CACHE_DIR"].as_deref(),
            Some(&*given.cache().to_string_lossy())
        );
        assert_eq!(
            env[RECORD_OF_TAR].as_deref(),
            Some(&*given.asked().to_string_lossy())
        );
        assert_eq!(std::fs::read_dir(given.cache()).unwrap().count(), 0);
        let first = std::env::split_paths(env["PATH"].as_ref().unwrap())
            .next()
            .unwrap();
        assert_eq!(first, given.bin());
        let mode = |p: &Path| std::fs::metadata(p).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode(given.dir.path()), 0o700);
        // It was run once when it was made, and that call is not kept.
        assert!(given.asked_to_unpack().is_none());
        // Called as Lake would call it, it fails, and the call is on record.
        let called = Command::new(first.join("tar"))
            .args(["-xzf", "build.tar.gz", "-C", "its build"])
            .env(RECORD_OF_TAR, given.asked())
            .current_dir(dir.path())
            .output()
            .unwrap();
        assert!(!called.status.success());
        let call = given.asked_to_unpack().unwrap();
        assert!(
            call.starts_with("in ") && call.ends_with(": tar -xzf build.tar.gz -C its build"),
            "{call}"
        );
    }

    #[test]
    fn a_tar_that_does_not_run_as_it_has_to_is_no_tar_of_a_run() {
        let dir = tempfile::tempdir().unwrap();
        // A program that is not there, as a `tar` is that cannot be started where it is: the
        // next `tar` on `PATH` would be run in its place. And one that does not fail.
        for program in [
            dir.path().join("no-such-program"),
            PathBuf::from("/bin/true"),
        ] {
            let e = FromSource::with_tar(&program).err().unwrap();
            assert_eq!(crate::advice::kind_of(&e), Kind::Usage);
            assert!(
                e.to_string().starts_with(
                    "--from-source: this run gives Lake a `tar` that unpacks nothing, `"
                ) && e.to_string().contains("does not run as it has to"),
                "{e}"
            );
        }
    }

    #[test]
    fn the_calls_of_the_tar_of_a_run_are_on_record() {
        let dir = tempfile::tempdir().unwrap();
        let record = dir.path().join(ASKED_TO_UNPACK);
        let args = |a: &[&str]| a.iter().map(|a| a.to_string()).collect::<Vec<_>>();
        record_a_call_of_tar(&record, Path::new("/p"), &args(&["-xzf", "a.tar.gz"])).unwrap();
        record_a_call_of_tar(&record, Path::new("/q"), &args(&["--version"])).unwrap();
        assert_eq!(
            std::fs::read_to_string(&record).unwrap(),
            "in /p: tar -xzf a.tar.gz\nin /q: tar --version\n"
        );
        // Run as itself, this program is no `tar`.
        assert_eq!(as_the_tar_of_a_run(), None);
    }

    #[test]
    fn lake_is_not_told_of_another_lean() {
        let dir = tempfile::tempdir().unwrap();
        let tc = Toolchain {
            bin: dir.path().join("bin"),
            version: String::new(),
            from_source: None,
        };
        let env = env_of(&tc.lake(dir.path()).unwrap());
        for removed in ["LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "LEAN"] {
            assert_eq!(env.get(removed), Some(&None), "{removed}");
        }
    }

    #[test]
    fn manifest_packages() {
        let text = r#"{"version":"1.2.0","packagesDir":".lake/packages","packages":[
            {"type":"git","name":"mathlib","rev":"0f1e2d","inputRev":"v1","subDir":null},
            {"type":"git","name":"sub","subDir":"lib"},
            {"type":"git","name":"«doc-gen4»","rev":"abc"},
            {"type":"path","name":"local","dir":"../local"},
            {"type":"path","name":"«my-lib»","dir":".lake/packages/sub/my-lib"},
            {"type":"path","name":"copied","dir":"../copied","copy":true}]}"#;
        let p = Path::new("/proj");
        let pinned = parse_manifest(p, text).unwrap();
        assert_eq!(pinned.packages_dir, PathBuf::from("/proj/.lake/packages"));
        assert_eq!(
            pinned.git,
            [
                GitDependency {
                    name: "mathlib".to_string(),
                    checkout: PathBuf::from("/proj/.lake/packages/mathlib"),
                    rev: Some("0f1e2d".to_string()),
                    input_rev: Some("v1".to_string()),
                },
                // A package in a subdirectory of its repository: the checkout is the
                // repository's.
                GitDependency {
                    name: "sub".to_string(),
                    checkout: PathBuf::from("/proj/.lake/packages/sub"),
                    rev: None,
                    input_rev: None,
                },
                // A name that is no identifier is quoted in the manifest, and not in the
                // name of the directory.
                GitDependency {
                    name: "doc-gen4".to_string(),
                    checkout: PathBuf::from("/proj/.lake/packages/doc-gen4"),
                    rev: Some("abc".to_string()),
                    input_rev: None,
                },
            ]
        );
        // The `path` dependencies are directories of the user's own; one that Lake copies
        // is built where the copy is.
        assert_eq!(
            pinned.paths,
            [
                PathBuf::from("/proj/../local"),
                PathBuf::from("/proj/.lake/packages/sub/my-lib"),
                PathBuf::from("/proj/.lake/packages/copied")
            ]
        );
        assert_eq!(pinned.path_names, ["local", "my-lib", "copied"]);
        assert_eq!(unquoted("a.«b-c».d"), "a.b-c.d");
        // Another directory for the packages, and a manifest without any.
        let elsewhere = r#"{"packagesDir":"deps","packages":[{"type":"git","name":"a"}]}"#;
        assert_eq!(
            parse_manifest(p, elsewhere).unwrap().git[0].checkout,
            PathBuf::from("/proj/deps/a")
        );
        let none = parse_manifest(p, r#"{"version":"1.2.0"}"#).unwrap();
        assert!(none.git.is_empty() && none.paths.is_empty());
        assert!(parse_manifest(p, "not json").is_err());
    }

    /// The library directory of a package, as Lake prints it.
    fn library_of(package: &Path) -> PathBuf {
        package.join(".lake/build/lib/lean")
    }

    /// Names, as a set.
    fn names(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|name| name.to_string()).collect()
    }

    /// The packages Lake loads besides the project's own.
    fn loaded(packages: &[&str]) -> BTreeSet<String> {
        names(packages)
    }

    /// [`check_dependencies`] for a project of which Lake loads the project itself and the
    /// dependency `library`.
    fn check_as_loaded(project: &Path) -> Result<()> {
        let libraries = [
            library_of(project),
            library_of(&project.join(".lake/packages/library")),
        ];
        check_dependencies(project, &libraries, &loaded(&["library"]))
    }

    /// [`check_dependencies`] for a project of which Lake loads the project itself and the
    /// packages `packages`, none of which has a library directory that is there.
    fn check_with(project: &Path, packages: &[&str]) -> Result<()> {
        let mut libraries = vec![library_of(project)];
        libraries.extend(packages.iter().map(|name| library_of(&project.join(name))));
        check_dependencies(project, &libraries, &loaded(packages))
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
        check_as_loaded(&project).unwrap();
        // What Lake builds there, and the repository ignores, is no file of the repository.
        let lib = checkout.join(".lake/build/lib/lean/Lib");
        std::fs::create_dir_all(&lib).unwrap();
        std::fs::write(lib.join("Defs.olean"), "built here").unwrap();
        check_as_loaded(&project).unwrap();
        // The same file, tracked.
        git_do(
            &checkout,
            &["add", "-f", ".lake/build/lib/lean/Lib/Defs.olean"],
        );
        git_do(&checkout, &["commit", "-q", "-m", "a compiled file"]);
        pin_the_checkout(&project);
        let e = check_as_loaded(&project).unwrap_err();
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
            // An archive of a module's compiled files, which Lake unpacks in place of
            // compiling, in a build directory of another name.
            (&["out/ir/Lib/Defs.ltar"][..], ""),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let (project, checkout) = project_with_a_git_dependency(dir.path());
            for file in tracked {
                let at = checkout.join(file);
                std::fs::create_dir_all(at.parent().unwrap()).unwrap();
                std::fs::write(at, "").unwrap();
                git_do(&checkout, &["add", "-f", file]);
            }
            let e = check_as_loaded(&project).unwrap_err();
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
        let e = check_as_loaded(&project).unwrap_err();
        assert!(
            format!("{e:#}").contains("it tracks `.lake` (in `"),
            "{e:#}"
        );
        // Sources whose names merely resemble one are none.
        let dir = tempfile::tempdir().unwrap();
        let (project, checkout) = project_with_a_git_dependency(dir.path());
        // Nor is the record of a build step alone, which a package can keep of a step
        // that is no Lean module.
        for file in [
            "Lib/olean.lean",
            "Lib/Defs.oleans",
            "lake/Notes.md",
            "x.lake/y",
            "widget/js/lake.trace",
            "Lib/ltar.lean",
        ] {
            let at = checkout.join(file);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, "").unwrap();
            git_do(&checkout, &["add", "-f", file]);
        }
        git_do(&checkout, &["commit", "-q", "-m", "more sources"]);
        pin_the_checkout(&project);
        check_as_loaded(&project).unwrap();
    }

    #[test]
    fn a_checkout_with_local_changes_is_refused() {
        use crate::advice::kind_of;
        let refusal = |project: &Path| {
            let e = check_as_loaded(project).unwrap_err();
            assert_eq!(kind_of(&e), Kind::DependencyChanged);
            format!("{e:#}")
        };
        let dir = tempfile::tempdir().unwrap();
        let (project, checkout) = project_with_a_git_dependency(dir.path());
        check_as_loaded(&project).unwrap();
        // What Lake writes into a package is no change, with a `.gitignore` for it or
        // without one, and neither is a file the repository ignores.
        std::fs::create_dir_all(checkout.join(".lake/build/lib/lean")).unwrap();
        std::fs::write(checkout.join(".lake/build/lib/lean/Lib.olean"), "").unwrap();
        check_as_loaded(&project).unwrap();
        git_do(&checkout, &["rm", "-q", ".gitignore"]);
        git_do(&checkout, &["commit", "-q", "-m", "no .gitignore"]);
        pin_the_checkout(&project);
        check_as_loaded(&project).unwrap();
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
        check_as_loaded(&project).unwrap();
        std::fs::remove_file(checkout.join("Lib/More.lean")).unwrap();
        assert!(refusal(&project).contains("has local changes: `Lib/More.lean` (in `"));
        git_do(&checkout, &["checkout", "-q", "--", "Lib/More.lean"]);
        check_as_loaded(&project).unwrap();
        // What a file manager leaves is no change; a file of another name is one, whatever
        // the user has git show of untracked files.
        std::fs::write(checkout.join("Lib/.DS_Store"), "").unwrap();
        check_as_loaded(&project).unwrap();
        git_do(&checkout, &["config", "status.showUntrackedFiles", "no"]);
        std::fs::write(checkout.join("Lib/Gen.lean"), "def gen : Nat := 4\n").unwrap();
        assert!(refusal(&project).contains("has local changes: `Lib/Gen.lean` (in `"));
        std::fs::remove_file(checkout.join("Lib/Gen.lean")).unwrap();
        check_as_loaded(&project).unwrap();
        // A file that git is told not to compare, edited or not.
        for mark in ["--assume-unchanged", "--skip-worktree"] {
            git_do(&checkout, &["update-index", mark, "Lib/Defs.lean"]);
            let said = refusal(&project);
            assert!(
                said.starts_with(
                    "the dependency `library` has local changes that git is told not to look \
                     for: `Lib/Defs.lean` is marked"
                ),
                "{mark}: {said}"
            );
            let unmark = mark.replacen("--", "--no-", 1);
            git_do(&checkout, &["update-index", &unmark, "Lib/Defs.lean"]);
            check_as_loaded(&project).unwrap();
        }
    }

    #[test]
    fn a_replacement_ref_does_not_hide_a_change() {
        let dir = tempfile::tempdir().unwrap();
        let (_, checkout) = project_with_a_git_dependency(dir.path());
        let id = || {
            let said = git(&checkout, &["rev-parse", "HEAD"]).unwrap();
            String::from_utf8_lossy(&said).trim().to_string()
        };
        let head = id();
        // Another commit, with another value; then the pinned one is checked out again, has the
        // other put in its place, and the files are the other's.
        git_do(&checkout, &["checkout", "-q", "--orphan", "another"]);
        let defs = checkout.join("Lib/Defs.lean");
        std::fs::write(&defs, "def secret : Nat := 2\n").unwrap();
        git_do(&checkout, &["add", "-A"]);
        git_do(&checkout, &["commit", "-q", "-m", "another"]);
        let another = id();
        git_do(&checkout, &["checkout", "-q", "--detach", &head]);
        refuse_local_changes("library", &checkout, Some(&head)).unwrap();
        git_do(&checkout, &["replace", &head, &another]);
        std::fs::write(&defs, "def secret : Nat := 2\n").unwrap();
        git_do(&checkout, &["add", "-A"]);
        // Git that follows the ref finds the pinned commit checked out, and no change.
        let status = git_command(&checkout, &["status", "--porcelain"])
            .env_remove("GIT_NO_REPLACE_OBJECTS")
            .output()
            .unwrap();
        assert!(status.status.success() && status.stdout.is_empty());
        assert_eq!(id(), head);
        let e = refuse_local_changes("library", &checkout, Some(&head)).unwrap_err();
        assert!(e.to_string().contains("`Lib/Defs.lean`"), "{e}");
    }

    #[test]
    fn a_file_taken_out_of_the_index_under_lakes_directory_is_a_change() {
        use crate::advice::kind_of;
        let dir = tempfile::tempdir().unwrap();
        let (project, checkout) = project_with_a_git_dependency(dir.path());
        let lib = checkout.join(".lake/build/lib/lean/Lib");
        std::fs::create_dir_all(&lib).unwrap();
        std::fs::write(lib.join("Defs.olean"), "came with the repository").unwrap();
        git_do(&checkout, &["add", "-f", ".lake"]);
        git_do(&checkout, &["commit", "-q", "-m", "its build directory"]);
        pin_the_checkout(&project);
        let e = check_as_loaded(&project).unwrap_err();
        assert_eq!(kind_of(&e), Kind::CompiledInRepository);
        // No longer tracked, and still there: the repository has it at the pinned commit.
        git_do(&checkout, &["rm", "-r", "-q", "--cached", ".lake"]);
        let e = check_as_loaded(&project).unwrap_err();
        assert_eq!(kind_of(&e), Kind::DependencyChanged);
        assert!(
            format!("{e:#}")
                .contains("has local changes: `.lake/build/lib/lean/Lib/Defs.olean` (in `"),
            "{e:#}"
        );
    }

    #[test]
    fn git_is_asked_whatever_the_environment_says() {
        let env = env_of(&git_command(Path::new("."), &["status"]));
        for removed in [
            "GIT_DIR",
            "GIT_WORK_TREE",
            "GIT_INDEX_FILE",
            "GIT_LITERAL_PATHSPECS",
            "GIT_GLOB_PATHSPECS",
            "GIT_NOGLOB_PATHSPECS",
            "GIT_ICASE_PATHSPECS",
        ] {
            assert_eq!(env.get(removed), Some(&None), "{removed}");
        }
        assert_eq!(env["LC_ALL"].as_deref(), Some("C"));
        assert_eq!(env["GIT_NO_REPLACE_OBJECTS"].as_deref(), Some("1"));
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
        // Only what git does not track is Lake's there: a file of the repository under that
        // directory that is edited, or taken out of the index, is a change.
        assert_eq!(
            files(b"D  .lake/build/x\0 M sub/.lake/y\0A  .lake/z\0?? .lake/build/w\0"),
            [".lake/build/x", "sub/.lake/y", ".lake/z"]
        );
        // What a file manager leaves, where git does not track it.
        assert_eq!(
            files(b"?? .DS_Store\0?? Lib/.DS_Store\0 M docs/.DS_Store\0?? Lib/x.DS_Store\0"),
            ["docs/.DS_Store", "Lib/x.DS_Store"]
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
        let e = check_as_loaded(&project).unwrap_err().to_string();
        assert!(
            e.starts_with(
                "the dependency `library` is a git dependency in `lake-manifest.json`, and `"
            ) && e.contains("is not the checkout of a git repository of its own (it is inside `"),
            "{e}"
        );
        // A directory that is in no repository at all: git's own words are kept.
        std::fs::remove_dir_all(project.join(".git")).unwrap();
        let e = format!("{:#}", check_as_loaded(&project).unwrap_err());
        assert!(
            e.contains("git does not answer for `") && e.contains("not a git repository"),
            "{e}"
        );
        // A path dependency is not asked about, and a project without a manifest has none.
        std::fs::write(
            project.join("lake-manifest.json"),
            r#"{"version":"1.2.0","packages":[{"type":"path","name":"local","dir":"local"}]}"#,
        )
        .unwrap();
        check_with(&project, &["local"]).unwrap();
        std::fs::remove_file(project.join("lake-manifest.json")).unwrap();
        check_with(&project, &[]).unwrap();
        // A package that Lake loads and the manifest does not have.
        let e = check_with(&project, &["local"]).unwrap_err();
        assert_eq!(crate::advice::kind_of(&e), Kind::UnpinnedPackage);
    }

    #[test]
    fn a_package_that_lake_does_not_load_is_not_asked_about() {
        use crate::advice::kind_of;
        let dir = tempfile::tempdir().unwrap();
        let (project, checkout) = project_with_a_git_dependency(dir.path());
        let head = String::from_utf8(git(&checkout, &["rev-parse", "HEAD"]).unwrap()).unwrap();
        // A second entry, quoted as the manifest quotes a name with a hyphen, that no
        // lakefile requires: Lake does not load it.
        std::fs::write(
            project.join("lake-manifest.json"),
            format!(
                r#"{{"version":"1.2.0","packagesDir":".lake/packages","packages":[
                {{"type":"git","name":"library","rev":"{}"}},
                {{"type":"git","name":"«doc-gen4»","rev":"0123"}}]}}"#,
                head.trim()
            ),
        )
        .unwrap();
        check_as_loaded(&project).unwrap();
        // Nor is it asked about where a checkout of it is there from another configuration
        // of the workspace, in whatever state.
        let other = project.join(".lake/packages/doc-gen4");
        std::fs::create_dir_all(other.join("Docs")).unwrap();
        check_as_loaded(&project).unwrap();
        // Loaded, it is held to the manifest as any other.
        let with_it = [
            library_of(&project),
            library_of(&checkout),
            library_of(&other),
        ];
        let both = loaded(&["library", "doc-gen4"]);
        let e = check_dependencies(&project, &with_it, &both).unwrap_err();
        assert!(
            format!("{e:#}").contains("the dependency `doc-gen4`"),
            "{e:#}"
        );
        // So it is where Lake has no package of its name, and a library directory of Lake's
        // list is in its checkout all the same: the directory of a package that builds
        // there.
        std::fs::create_dir_all(project.join("carrier")).unwrap();
        let with_a_path = |git: &str| {
            format!(
                r#"{{"version":"1.2.0","packages":[{git}
                {{"type":"path","name":"carrier","dir":"carrier"}}]}}"#
            )
        };
        let two = format!(
            r#"{{"type":"git","name":"library","rev":"{}"}},
            {{"type":"git","name":"«doc-gen4»","rev":"0123"}},"#,
            head.trim()
        );
        std::fs::write(project.join("lake-manifest.json"), with_a_path(&two)).unwrap();
        let e =
            check_dependencies(&project, &with_it, &loaded(&["library", "carrier"])).unwrap_err();
        assert!(
            format!("{e:#}").contains("the dependency `doc-gen4`"),
            "{e:#}"
        );
        // A package that is loaded and that the manifest does not have at all.
        std::fs::write(
            project.join("lake-manifest.json"),
            format!(
                r#"{{"version":"1.2.0","packages":[{{"type":"git","name":"library","rev":"{}"}}]}}"#,
                head.trim()
            ),
        )
        .unwrap();
        let e = check_dependencies(&project, &with_it, &both).unwrap_err();
        assert_eq!(kind_of(&e), Kind::UnpinnedPackage);
        assert!(
            e.to_string()
                .starts_with("the package `doc-gen4` is not the one `lake-manifest.json` pins"),
            "{e}"
        );
        // One library directory more than the packages Lake names: a package is loaded
        // that was not asked about.
        let e = check_dependencies(&project, &with_it, &loaded(&["library"])).unwrap_err();
        assert_eq!(kind_of(&e), Kind::UnpinnedPackage);
        assert!(
            e.to_string().starts_with(
                "the library directories of the workspace are not those of the packages \
                 `lake-manifest.json` pins: Lake compiles the workspace against 3 of them"
            ),
            "{e}"
        );
        assert!(!e.to_string().contains("a name without a `/`"), "{e}");
        // Where the manifest has a package that Lake cannot be asked about, the refusal
        // names it and says what to do.
        let slashed = format!(
            r#"{{"version":"1.2.0","packages":[
            {{"type":"git","name":"library","rev":"{}"}},
            {{"type":"path","name":"«with/slash»","dir":"carrier"}}]}}"#,
            head.trim()
        );
        std::fs::write(project.join("lake-manifest.json"), slashed).unwrap();
        let named = loaded(&["library", "with/slash"]);
        let four = [&with_it[..], &[library_of(&project.join("carrier"))]].concat();
        let e = check_dependencies(&project, &four, &named).unwrap_err();
        assert_eq!(kind_of(&e), Kind::UnpinnedPackage);
        assert!(
            e.to_string().contains(
                "makes the project and 2 other package(s). Lake cannot be asked what the \
                 package `with/slash` requires, for the `/` in its name"
            ) && e
                .to_string()
                .ends_with("Give the package a name without a `/`"),
            "{e}"
        );
        // As many as the packages, and one of them in no package that was looked at.
        std::fs::create_dir_all(library_of(&other)).unwrap();
        let one = format!(
            r#"{{"type":"git","name":"library","rev":"{}"}},"#,
            head.trim()
        );
        std::fs::write(project.join("lake-manifest.json"), with_a_path(&one)).unwrap();
        let e =
            check_dependencies(&project, &with_it, &loaded(&["library", "carrier"])).unwrap_err();
        assert_eq!(kind_of(&e), Kind::UnpinnedPackage);
        assert!(
            e.to_string().starts_with(&format!(
                "the library directory `{}` is of no package that `lake-manifest.json` pins",
                library_of(&other).display()
            )),
            "{e}"
        );
    }

    #[test]
    fn lake_answers_with_what_each_package_requires() {
        // One list for each question: the project's, and each package's.
        let answer = "[\"second.1\",\"first.2\"]\n[\"«doc-gen4».4\"]\n[\"a.b.3\"]\n[]\n";
        assert_eq!(
            packages_in(answer, 4).unwrap(),
            names(&["second", "first", "doc-gen4", "a.b"])
        );
        assert!(packages_in("[]\n", 1).unwrap().is_empty());
        assert!(packages_in("[] []", 2).unwrap().is_empty());
        // Fewer answers than questions, or more; and what is no package with its place.
        assert!(packages_in("[]\n", 2).is_err());
        assert!(packages_in("[]\n[]\n", 1).is_err());
        for odd in ["", "{}", r#"["library"]"#, r#"["library.x"]"#, r#"[".1"]"#] {
            assert!(packages_in(odd, 1).is_err(), "{odd}");
        }
        // A name that is no package of the workspace.
        assert_eq!(
            unknown_package("error: unknown package `shadowing`\n"),
            Some("shadowing")
        );
        assert_eq!(unknown_package("error: build failed"), None);
        // It is one of the names asked for, however Lake writes it.
        let asked = ["library", "«doc-gen4»"];
        assert_eq!(asked_as(&asked, "«doc-gen4»"), Some("«doc-gen4»"));
        assert_eq!(asked_as(&asked, "doc-gen4"), Some("«doc-gen4»"));
        assert_eq!(asked_as(&asked, "library"), Some("library"));
        assert_eq!(asked_as(&asked, "«with"), None);
        // Where two names asked for differ in their spelling alone, it is the one Lake wrote.
        let twice = ["«a.b»", "a.b"];
        assert_eq!(asked_as(&twice, "a.b"), Some("a.b"));
        assert_eq!(asked_as(&twice, "«a.b»"), Some("«a.b»"));
        // The project itself, which a dependency requires back, is at place 0 and is no
        // package beside the project.
        assert_eq!(
            packages_in("[\"back.1\",\"library.2\"]\n[\"project.0\"]\n[]\n", 3).unwrap(),
            names(&["back", "library"])
        );
    }

    #[test]
    fn an_entry_that_is_no_package_is_not_asked_for_again() {
        // The manifest lists `stale`, which Lake does not load, and one package under two
        // spellings: `a.b`, a directory elsewhere, and `«a.b»`, which Lake loads and which
        // requires `library`. Lake knows no package `a.b`, and names `«a.b»` by the name its
        // directory has, which is `a.b`.
        let pinned = parse_manifest(
            Path::new("/proj"),
            r#"{"packages":[
            {"type":"git","name":"stale"},
            {"type":"path","name":"a.b","dir":"elsewhere"},
            {"type":"git","name":"«a.b»"},
            {"type":"git","name":"library"}]}"#,
        )
        .unwrap();
        let libraries = [
            PathBuf::from("/proj/.lake/build/lib/lean"),
            PathBuf::from("/proj/.lake/packages/a.b/.lake/build/lib/lean"),
            PathBuf::from("/proj/.lake/packages/library/.lake/build/lib/lean"),
        ];
        let lake = |asked: &[&str]| -> Asked {
            if let Some(unknown) = asked.iter().find(|name| ["stale", "a.b"].contains(name)) {
                return Asked::NotAPackage(unknown.to_string());
            }
            let mut required = names(&["a.b"]);
            if asked.contains(&"«a.b»") {
                required.insert("library".to_string());
            }
            Asked::Required(required)
        };
        let mut questions = Vec::new();
        let loaded = loaded_by_asking(&pinned.listed, &libraries, "stale", |asked| {
            questions.push(asked.join(" "));
            assert!(questions.len() < 10, "asked without end: {questions:?}");
            Ok(lake(asked))
        })
        .unwrap();
        // `a.b` is asked for once, when the answer names it, and no more after Lake said
        // that it has no such package; the name stays in what Lake loads.
        assert_eq!(
            questions,
            ["«a.b» library", "«a.b» library a.b", "«a.b» library"]
        );
        assert_eq!(loaded, names(&["a.b", "library"]));
        // The same where the entry is the one the first question failed on.
        let mut questions = 0;
        let loaded = loaded_by_asking(&pinned.listed[1..], &libraries, "a.b", |asked| {
            questions += 1;
            assert!(questions < 10, "asked without end");
            Ok(lake(asked))
        })
        .unwrap();
        assert_eq!((questions, loaded), (1, names(&["a.b", "library"])));
    }

    #[test]
    fn an_output_directory_in_lake_is_refused_with_from_source() {
        use crate::advice::kind_of;
        let dir = tempfile::tempdir().unwrap();
        let project = dir.path().canonicalize().unwrap().join("project");
        std::fs::create_dir_all(project.join(".lake/build")).unwrap();
        let named = ["project".to_string()];
        let refused = |out: &Path| {
            let e = refuse_an_output_in_lake(&project, out, &named).unwrap_err();
            assert_eq!(kind_of(&e), Kind::Usage);
            assert!(
                e.to_string()
                    .starts_with("--from-source: the output directory `")
                    && e.to_string().ends_with("Give an `--out` outside `.lake`"),
                "{e}"
            );
        };
        // In the build directory, there or not yet; in the checkout of a dependency; `.lake`
        // itself.
        refused(&project.join(".lake/build/proof"));
        std::fs::create_dir_all(project.join(".lake/build/proof/public")).unwrap();
        refused(&project.join(".lake/build/proof"));
        refused(&project.join(".lake/packages/library/.lake/build/out"));
        refused(&project.join(".lake"));
        // By a link that leads there.
        std::os::unix::fs::symlink(project.join(".lake/build"), project.join("built")).unwrap();
        refused(&project.join("built/proof"));
        // Without `--from-source` nothing is removed, and nothing refused.
        refuse_an_output_in_lake(&project, &project.join(".lake/build/proof"), &[]).unwrap();
        // Outside `.lake`: beside it, above the project, and by a path that leaves it again.
        for out in ["out", "../out", ".lake/../out", ".lakes/out"] {
            refuse_an_output_in_lake(&project, &project.join(out), &named).unwrap();
        }
        // The project's `.lake` is a link to a directory elsewhere: an output directory
        // there is in it, however it is written.
        let other = dir.path().canonicalize().unwrap().join("other");
        std::fs::create_dir_all(other.join("project")).unwrap();
        std::fs::create_dir_all(other.join("store/build")).unwrap();
        std::os::unix::fs::symlink(other.join("store"), other.join("project/.lake")).unwrap();
        let e = refuse_an_output_in_lake(
            &other.join("project"),
            &other.join("store/build/proof"),
            &named,
        );
        assert!(e.is_err());
        let e = refuse_an_output_in_lake(
            &other.join("project"),
            &other.join("project/.lake/build/proof"),
            &named,
        );
        assert!(e.is_err());
        refuse_an_output_in_lake(&other.join("project"), &other.join("out"), &named).unwrap();
    }

    #[test]
    fn lake_is_asked_for_the_entries_as_the_manifest_spells_them() {
        let p = Path::new("/proj");
        let pinned = parse_manifest(
            p,
            r#"{"packages":[
            {"type":"git","name":"mathlib"},
            {"type":"git","name":"«doc-gen4»"},
            {"type":"git","name":"«dotted.name»"},
            {"type":"git","name":"«with/slash»"},
            {"type":"path","name":"local","dir":"../local"},
            {"type":"path","name":"copied","dir":"../copied","copy":true}]}"#,
        )
        .unwrap();
        let spelled: Vec<&str> = pinned.listed.iter().map(|e| &*e.spelled).collect();
        assert_eq!(
            spelled,
            [
                "mathlib",
                "«doc-gen4»",
                "«dotted.name»",
                "«with/slash»",
                "local",
                "copied"
            ]
        );
        // A name with a `/` is not asked for.
        let asked: Vec<&str> = pinned.listed.iter().filter_map(Listed::to_ask).collect();
        assert_eq!(
            asked,
            ["mathlib", "«doc-gen4»", "«dotted.name»", "local", "copied"]
        );
        // The directory of each: the checkout, the directory of a `path` entry, its copy.
        let dirs: Vec<&Path> = pinned.listed.iter().map(|e| &*e.dir).collect();
        assert_eq!(
            dirs,
            [
                Path::new("/proj/.lake/packages/mathlib"),
                Path::new("/proj/.lake/packages/doc-gen4"),
                Path::new("/proj/.lake/packages/dotted.name"),
                Path::new("/proj/.lake/packages/with/slash"),
                Path::new("/proj/../local"),
                Path::new("/proj/.lake/packages/copied"),
            ]
        );
        // Which of them build where Lake's list says: a library directory begins with the
        // package's directory, whatever follows.
        let libraries = [
            PathBuf::from("/proj/.lake/build/lib/lean"),
            PathBuf::from("/proj/.lake/packages/mathlib/.lake/build/lib/lean"),
            PathBuf::from("/proj/.lake/packages/doc-gen4/../../outside/lib/lean"),
            PathBuf::from("/proj/../local/.lake/build/lib/lean"),
        ];
        let building: Vec<&str> = pinned
            .listed
            .iter()
            .filter(|entry| begins_a_library(&entry.dir, &libraries))
            .map(|entry| &*entry.spelled)
            .collect();
        assert_eq!(building, ["mathlib", "«doc-gen4»", "local"]);
    }

    #[test]
    fn a_package_lake_loads_is_held_to_its_repository_wherever_it_builds() {
        use crate::advice::kind_of;
        let dir = tempfile::tempdir().unwrap();
        let (project, checkout) = project_with_a_git_dependency(dir.path());
        // The package builds outside its checkout, in the project's `.lake`: Lake prints
        // its library directory as the checkout followed by where the lakefile says.
        let libraries = [
            library_of(&project),
            checkout.join("../../outside/lib/lean"),
        ];
        std::fs::create_dir_all(project.join(".lake/outside/lib/lean")).unwrap();
        let only = loaded(&["library"]);
        check_dependencies(&project, &libraries, &only).unwrap();
        // A source edited in the checkout.
        std::fs::write(checkout.join("Lib/Defs.lean"), "def secret : Nat := 2\n").unwrap();
        let e = check_dependencies(&project, &libraries, &only).unwrap_err();
        assert_eq!(kind_of(&e), Kind::DependencyChanged);
        git_do(&checkout, &["checkout", "-q", "--", "Lib/Defs.lean"]);
        // An archive of a module, tracked, while the library is in another package's
        // checkout, which is itself as its repository has it.
        let other = project.join(".lake/packages/carrier");
        std::fs::create_dir_all(other.join("store")).unwrap();
        std::fs::write(other.join("lakefile.toml"), "name = \"carrier\"\n").unwrap();
        git_do(&other, &["init", "-q"]);
        git_do(&other, &["add", "-A"]);
        git_do(&other, &["commit", "-q", "-m", "a package"]);
        std::fs::create_dir_all(checkout.join("out/ir/Lib")).unwrap();
        std::fs::write(checkout.join("out/ir/Lib/Defs.ltar"), "an archive").unwrap();
        git_do(&checkout, &["add", "-f", "out/ir/Lib/Defs.ltar"]);
        git_do(&checkout, &["commit", "-q", "-m", "an archive"]);
        let head = |dir: &Path| {
            String::from_utf8(git(dir, &["rev-parse", "HEAD"]).unwrap())
                .unwrap()
                .trim()
                .to_string()
        };
        std::fs::write(
            project.join("lake-manifest.json"),
            format!(
                r#"{{"version":"1.2.0","packages":[
                {{"type":"git","name":"library","rev":"{}"}},
                {{"type":"git","name":"carrier","rev":"{}"}}]}}"#,
                head(&checkout),
                head(&other)
            ),
        )
        .unwrap();
        let libraries = [
            library_of(&project),
            checkout.join("out/../../carrier/store"),
            library_of(&other),
        ];
        let e =
            check_dependencies(&project, &libraries, &loaded(&["library", "carrier"])).unwrap_err();
        assert_eq!(kind_of(&e), Kind::CompiledInRepository);
        assert!(
            format!("{e:#}").starts_with("the dependency `library` carries compiled files"),
            "{e:#}"
        );
    }

    #[test]
    fn a_colon_in_what_lake_joins_into_its_list_is_refused() {
        use crate::advice::kind_of;
        let refused = |e: anyhow::Error, what: &str| {
            assert_eq!(kind_of(&e), Kind::Usage);
            let said = e.to_string();
            assert!(
                said.starts_with(what) && said.contains("has a `:` in it"),
                "{said}"
            );
        };
        refuse_a_colon("the project's directory", Path::new("/home/me/project")).unwrap();
        refused(
            refuse_a_colon("the project's directory", Path::new("/home/a:b/project")).unwrap_err(),
            "the project's directory `/home/a:b/project`",
        );
        let p = Path::new("/proj");
        let manifest = |packages: &str| {
            parse_manifest(
                p,
                &format!(r#"{{"packagesDir":"deps","packages":[{packages}]}}"#),
            )
            .unwrap()
        };
        manifest(r#"{"type":"git","name":"library"},{"type":"path","name":"own","dir":"../own"}"#)
            .refuse_colons()
            .unwrap();
        refused(
            manifest(r#"{"type":"git","name":"«x:y»"}"#)
                .refuse_colons()
                .unwrap_err(),
            "the name of the package `x:y`",
        );
        refused(
            manifest(r#"{"type":"path","name":"«x:y»","dir":"../own"}"#)
                .refuse_colons()
                .unwrap_err(),
            "the name of the package `x:y`",
        );
        refused(
            manifest(r#"{"type":"path","name":"own","dir":"../a:b"}"#)
                .refuse_colons()
                .unwrap_err(),
            "the directory of the `path` dependency `/proj/../a:b`",
        );
        let elsewhere = parse_manifest(p, r#"{"packagesDir":"de:ps","packages":[]}"#).unwrap();
        refused(
            elsewhere.refuse_colons().unwrap_err(),
            "the directory of the packages `/proj/de:ps`",
        );
        // A package that Lake loads under such a name, whatever the manifest has.
        let dir = tempfile::tempdir().unwrap();
        let (project, _) = project_with_a_git_dependency(dir.path());
        let libraries = [library_of(&project)];
        refused(
            check_dependencies(&project, &libraries, &loaded(&["library", "x:y"])).unwrap_err(),
            "the name of the package `x:y`",
        );
    }

    #[test]
    fn a_variable_without_a_word_lake_reads_is_not_the_users_choice() {
        use std::ffi::OsStr;
        for word in [
            "true", "TRUE", "1", "on", "y", "yes", "t", "false", "0", "off", "No", "n", "f",
        ] {
            assert!(says_what_lake_is_to_do(Some(OsStr::new(word))), "{word}");
        }
        for word in ["", " ", "2", "maybe", "true "] {
            assert!(!says_what_lake_is_to_do(Some(OsStr::new(word))), "`{word}`");
        }
        assert!(!says_what_lake_is_to_do(None));
    }

    #[test]
    fn the_line_on_prebuilt_builds_is_not_for_a_failure_in_the_file_itself() {
        let failed = |targets: &str| {
            format!(
                "✖ [3/6] Building Lib.Defs (184ms)\nerror: Lib/Defs.lean:1:0: no\n\
                 Some required targets logged failures:\n{targets}error: build failed\n"
            )
        };
        assert!(failed_in_the_file_alone(
            &failed("- Challenge\n"),
            "Challenge"
        ));
        assert!(failed_in_the_file_alone(
            &failed("- My.«odd-name»\n"),
            "My.odd-name"
        ));
        // Another module failed, or one more: it can be a package's.
        assert!(!failed_in_the_file_alone(
            &failed("- Lib.Defs\n"),
            "Challenge"
        ));
        assert!(!failed_in_the_file_alone(
            &failed("- Challenge\n- Lib.Defs\n"),
            "Challenge"
        ));
        assert!(!failed_in_the_file_alone(
            &failed("- library/extraDep\n"),
            "Challenge"
        ));
        // Lake did not say what failed.
        assert!(!failed_in_the_file_alone(&failed(""), "Challenge"));
        assert!(!failed_in_the_file_alone(
            "error: no such file\n",
            "Challenge"
        ));
        assert!(NO_PREBUILT_BUILDS.starts_with("note: for the case that"));
    }

    #[test]
    fn a_library_is_of_a_package_by_the_path_lake_prints() {
        use crate::advice::kind_of;
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();
        let project = root.join("project");
        let made = |dir: PathBuf| {
            std::fs::create_dir_all(&dir).unwrap();
            dir
        };
        let checked = Checked {
            packages_dir: project.join(".lake/packages"),
            checkouts: vec![project.join(".lake/packages/library")],
            paths: vec![
                project.join("../local"),
                project.join(".lake/packages/copied"),
            ],
        };
        // The project's own, a checkout's, a `path` dependency's beside the project, and
        // the copy Lake made of one.
        let own = made(library_of(&project));
        let its = made(library_of(&project.join(".lake/packages/library")));
        let local = made(library_of(&root.join("local")));
        let copied = made(library_of(&project.join(".lake/packages/copied")));
        let as_lake_prints_it = project.join("../local/.lake/build/lib/lean");
        checked
            .require_the_libraries(
                &project,
                &[own.clone(), its, local, copied, as_lake_prints_it],
            )
            .unwrap();
        // One that is not there holds nothing.
        checked
            .require_the_libraries(&project, &[root.join("nowhere/.lake/build/lib/lean")])
            .unwrap();
        // In the directory of the checkouts and no checkout that was looked at; elsewhere;
        // and one that a package builds outside its own directory.
        let unknown = made(library_of(&project.join(".lake/packages/unknown")));
        let elsewhere = made(library_of(&root.join("elsewhere")));
        let outside =
            project.join(".lake/packages/library/../../../../elsewhere/.lake/build/lib/lean");
        for library in [unknown, elsewhere, outside] {
            let e = checked
                .require_the_libraries(&project, &[own.clone(), library.clone()])
                .unwrap_err();
            assert_eq!(kind_of(&e), Kind::UnpinnedPackage, "{}", library.display());
        }
    }

    #[test]
    fn a_package_whose_build_directory_is_a_link_is_in_its_place() {
        let dir = tempfile::tempdir().unwrap();
        let (project, checkout) = project_with_a_git_dependency(dir.path());
        // The project's `.lake` moves to another disk, and a link takes its place.
        let disk = dir.path().canonicalize().unwrap().join("disk");
        std::fs::rename(project.join(".lake"), &disk).unwrap();
        std::os::unix::fs::symlink(&disk, project.join(".lake")).unwrap();
        std::fs::create_dir_all(library_of(&project)).unwrap();
        std::fs::create_dir_all(library_of(&checkout)).unwrap();
        assert!(!library_of(&project)
            .canonicalize()
            .unwrap()
            .starts_with(&project));
        check_as_loaded(&project).unwrap();
        // So does the build directory of a dependency alone.
        let far = dir.path().canonicalize().unwrap().join("far");
        std::fs::rename(checkout.join(".lake"), &far).unwrap();
        std::os::unix::fs::symlink(&far, checkout.join(".lake")).unwrap();
        check_as_loaded(&project).unwrap();
        // A path that leaves the directory again is not in it.
        assert!(lies_in(&project.join(".lake/build"), &project));
        assert!(!lies_in(&project.join("../elsewhere"), &project));
        assert!(!lies_in(&project.join(".lake/../../elsewhere"), &project));
    }

    #[test]
    fn a_manifest_that_lake_calls_out_of_date_is_refused() {
        let warning = |what: &str, name: &str| {
            format!(
                "warning: manifest out of date: {what} of dependency '{name}' changed; use `lake \
                 update {name}` to update it\n"
            )
        };
        let refusal = |said: &str| {
            let e = refuse_an_outdated_manifest(said).unwrap_err();
            assert_eq!(crate::advice::kind_of(&e), Kind::ManifestOutOfDate);
            e.to_string()
        };
        let one = refusal(&warning("git url", "dev"));
        assert!(
            one.contains("different sources for the dependency `dev` (another git url): "),
            "{one}"
        );
        assert!(one.contains("`lake update dev`"), "{one}");
        let several = refusal(&format!(
            "info: dev: checking out revision\n{}{}{}",
            warning("git url", "dev"),
            warning("git revision", "dev"),
            warning("source kind (git/path)", "«doc-gen4»")
        ));
        assert!(
            several.contains(
                "`dev` (another git url and git revision), and for `doc-gen4` (another source \
                 kind (git/path)): "
            ),
            "{several}"
        );
        // The directory of the packages is no source, and Lake says other things as well.
        for said in [
            "",
            "warning: manifest out of date: packages directory changed; use `lake update` to \
             rebuild the manifest (warning: this will update ALL workspace dependencies)\n",
            "warning: dev: repository has local changes\n",
        ] {
            refuse_an_outdated_manifest(said).unwrap();
        }
    }

    #[test]
    fn an_entry_pins_the_commit_that_was_asked_for() {
        let dir = tempfile::tempdir().unwrap();
        let (project, checkout) = project_with_a_git_dependency(dir.path());
        let id = |what: &str| {
            let said = git(&checkout, &["rev-parse", what]).unwrap();
            String::from_utf8_lossy(&said).trim().to_string()
        };
        let head = id("HEAD");
        git_do(&checkout, &["tag", "-a", "-m", "a release", "v1"]);
        let tag = id("v1");
        assert_ne!(tag, head);
        let other = "0123456789abcdef0123456789abcdef01234567";
        let held = |asked: &str, rev: &str| {
            let text = format!(
                r#"{{"packages":[{{"type":"git","name":"dep","rev":"{rev}","inputRev":"{asked}"}}]}}"#
            );
            let mut pinned = parse_manifest(&project, &text).unwrap();
            pinned.git[0].checkout = checkout.clone();
            pinned.refuse_another_commit()
        };
        // The same commit, in either case; a tag or a branch, which says nothing of a commit;
        // and the id of a tag, for which Lake pins the commit it is of.
        held(&head, &head).unwrap();
        held(&head.to_uppercase(), &head).unwrap();
        held("v1", &head).unwrap();
        held("main", other).unwrap();
        held(&tag, &head).unwrap();
        // Another commit than was asked for, whichever of the two is checked out.
        for (asked, rev) in [(other, &*head), (&head, other), (&tag, other)] {
            let e = held(asked, rev).unwrap_err();
            assert_eq!(crate::advice::kind_of(&e), Kind::ManifestOutOfDate);
            let said = e.to_string();
            assert!(said.contains("`dep`") && said.contains(asked), "{said}");
            assert!(said.contains(rev), "{said}");
        }
        // A replacement ref in the checkout, which would have git answer for the commit that was
        // asked for with the tag of another one, is not followed.
        git_do(&checkout, &["checkout", "-q", "--orphan", "another"]);
        git_do(&checkout, &["commit", "-q", "-m", "another"]);
        git_do(&checkout, &["tag", "-a", "-m", "another release", "v2"]);
        let another = id("HEAD");
        let replaced = format!("refs/replace/{head}");
        git_do(&checkout, &["update-ref", &replaced, &id("v2")]);
        let commit = format!("{head}^{{commit}}");
        let followed = git_command(&checkout, &["rev-parse", "--verify", &commit])
            .env_remove("GIT_NO_REPLACE_OBJECTS")
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&followed.stdout).trim(), another);
        assert!(held(&head, &another).is_err());
        held(&another, &another).unwrap();
        // A manifest without the field is from before Lake wrote it.
        let old = r#"{"packages":[{"type":"git","name":"dep","rev":"0f1e2d"}]}"#;
        let old = parse_manifest(&project, old).unwrap();
        old.refuse_another_commit().unwrap();
    }

    #[test]
    fn an_override_of_the_manifest_is_refused() {
        use crate::advice::kind_of;
        let dir = tempfile::tempdir().unwrap();
        let (project, _) = project_with_a_git_dependency(dir.path());
        let overrides = project.join(PACKAGE_OVERRIDES);
        // Lake's file without an entry replaces nothing.
        std::fs::write(&overrides, r#"{"schemaVersion":"1.2.0","packages":[]}"#).unwrap();
        check_as_loaded(&project).unwrap();
        std::fs::write(
            &overrides,
            r#"{"schemaVersion":"1.2.0","packages":[
            {"type":"path","name":"library","dir":"../elsewhere"},
            {"type":"path","name":"«my-lib»","dir":"../other"}]}"#,
        )
        .unwrap();
        let e = check_as_loaded(&project).unwrap_err();
        assert_eq!(kind_of(&e), Kind::UnpinnedPackage);
        let said = e.to_string();
        assert!(
            said.starts_with("the package `library` is not the one `lake-manifest.json` pins: `")
                && said.ends_with("replaces the manifest's entry for it, and for 1 more"),
            "{said}"
        );
        // A file there that cannot be read as one is not passed over.
        std::fs::write(&overrides, "not json").unwrap();
        assert!(check_as_loaded(&project).is_err());
    }

    #[test]
    fn compiled_files_in_the_projects_own_repository_are_refused() {
        use crate::advice::kind_of;
        let dir = tempfile::tempdir().unwrap();
        let project = dir.path().canonicalize().unwrap().join("repo/project");
        std::fs::create_dir_all(project.join(".lake/build/lib/lean")).unwrap();
        std::fs::write(
            project.join("Challenge.lean"),
            "theorem t : True := trivial\n",
        )
        .unwrap();
        std::fs::write(
            project.join(".lake/build/lib/lean/Challenge.olean"),
            "built",
        )
        .unwrap();
        // In no repository: a directory of the user's own.
        check_with(&project, &[]).unwrap();
        // In a repository that tracks the sources, and a compiled file elsewhere in it.
        let repo = project.parent().unwrap();
        std::fs::create_dir_all(repo.join("other")).unwrap();
        std::fs::write(repo.join("other/Old.olean"), "").unwrap();
        git_do(repo, &["init", "-q"]);
        git_do(repo, &["add", "project/Challenge.lean", "other/Old.olean"]);
        git_do(repo, &["commit", "-q", "-m", "sources"]);
        check_with(&project, &[]).unwrap();
        // The project's build directory, tracked.
        git_do(repo, &["add", "-f", "project/.lake"]);
        let e = check_with(&project, &[]).unwrap_err();
        assert_eq!(kind_of(&e), Kind::CompiledInRepository);
        assert!(
            e.to_string().starts_with(
                "the project carries compiled files in its repository: it tracks \
                 `.lake/build/lib/lean/Challenge.olean` (in `"
            ),
            "{e}"
        );
    }

    #[test]
    fn the_files_a_refusal_names() {
        assert_eq!(
            tracked_in(b"H a b/c.olean\0h d\0S e\0"),
            [
                Tracked {
                    mark: b'H',
                    path: "a b/c.olean".to_string()
                },
                Tracked {
                    mark: b'h',
                    path: "d".to_string()
                },
                Tracked {
                    mark: b'S',
                    path: "e".to_string()
                },
            ]
        );
        assert!(tracked_in(b"").is_empty());
        let files: Vec<String> = ["x", "y", "z"].iter().map(|f| f.to_string()).collect();
        assert_eq!(first_of(&files[..1]), "`x`");
        assert_eq!(first_of(&files), "`x` and 2 more");
    }

    #[test]
    fn the_files_own_module_is_apart_unless_a_module_beside_it_reads_it() {
        let p = Path::new("/p");
        let tc = Toolchain {
            bin: PathBuf::from("/no/toolchain/bin"),
            version: String::new(),
            from_source: None,
        };
        let own = "/p/.lake/build/lib/lean";
        let dep = "/p/.lake/packages/library/.lake/build/lib/lean";
        let defs = format!("{dep}/Lib/Defs.olean");
        let challenge = || {
            built_as(
                "Challenge",
                Path::new(&format!("{own}/Challenge.olean")),
                &setup_json("Challenge", false, &[("Lib.Defs", &[&[&defs]])]),
            )
        };
        let beside = |module: &str, imports: &[(&str, &[&[&str]])]| {
            built_as(
                module,
                Path::new(&format!("{own}/{module}.olean")),
                &setup_json(module, false, imports),
            )
        };
        let besides = |named: &Named| -> Vec<String> {
            named
                .files_besides_the_file()
                .map(|(module, _, _)| module.to_string())
                .collect()
        };
        // The file alone: an export of what it imports does not read the file's own module.
        let named = tc.name_what_is_read(p, &[challenge()]).unwrap();
        assert_eq!(
            named.modules().collect::<Vec<_>>(),
            ["Challenge", "Lib.Defs"]
        );
        assert_eq!(besides(&named), ["Lib.Defs"]);
        // With a module beside it that does not import it.
        let extra = beside("Extra", &[("Lib.Defs", &[&[&defs]])]);
        let mut named = tc.name_what_is_read(p, &[challenge(), extra]).unwrap();
        assert_eq!(besides(&named), ["Extra", "Lib.Defs"]);
        // Named as a `--public-module` itself, it is read.
        named.the_file_is_read();
        assert_eq!(besides(&named), ["Challenge", "Extra", "Lib.Defs"]);
        // With a module beside it that imports it, it is read as well.
        let user = beside(
            "User",
            &[
                ("Challenge", &[&[&format!("{own}/Challenge.olean")]]),
                ("Lib.Defs", &[&[&defs]]),
            ],
        );
        let named = tc.name_what_is_read(p, &[challenge(), user]).unwrap();
        assert_eq!(besides(&named), ["Challenge", "Lib.Defs", "User"]);
    }
}
