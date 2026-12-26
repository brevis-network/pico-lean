//! The Lean side: the lake project, the pinned toolchain, `lake build` and the toolchain's own
//! `leanexport`.

use std::{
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

    /// Where `leanexport` reads the file's module from: its place in the project's own library
    /// directory, the first on `LEAN_PATH`.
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
        Ok(Self { bin, version })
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
        toolchain_has_module(&self.bin.join("../lib/lean"), module)
    }

    /// `lake` in `project`, as this tool runs it. Where Lake's artifact cache is on, Lake keeps
    /// what it builds in the cache, and names it there, unless it is told to restore the files
    /// to the build directory, which is where `leanexport` reads them. `LAKE_RESTORE_ARTIFACTS`
    /// tells it so; a lakefile that sets `restoreAllArtifacts` itself is not overridden.
    fn lake(&self, project: &Path) -> Result<Command> {
        let mut lake = Command::new(self.bin.join("lake"));
        lake.current_dir(project)
            .env("PATH", self.path_env()?)
            .env("LAKE_RESTORE_ARTIFACTS", "true");
        Ok(lake)
    }

    /// `lake build` of `file` and of `more`, output into `log`, and then the requirement that
    /// Lake built `file` as the module `leanexport` reads for it. The file named on the
    /// command line is then the source of what is exported: no target of the same name, of
    /// this project or of a dependency, stands in for it.
    ///
    /// An error quotes the log's tail only if `show_tail`: the log of a private build can
    /// contain private source. With the tail the build is the Challenge's or a public
    /// module's, without it the proof's: the kind of the error when Lean refuses the build.
    pub fn build(
        &self,
        project: &Path,
        file: &ProjectFile,
        more: &[LakeTarget],
        log: &Path,
        show_tail: bool,
    ) -> Result<()> {
        let mut targets = vec![file.target()];
        targets.extend_from_slice(more);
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
            let kind = if show_tail {
                Kind::PublicBuild
            } else {
                Kind::ProofBuild
            };
            return Err(kind.of(lake_failed(&command, log, &text, show_tail)));
        }
        self.require_its_module(project, file, log, show_tail)
    }

    /// Ask Lake which `.olean` it makes of the source `file` (`lake query`, after the build),
    /// and require it to be the one `leanexport` reads for the file's module name.
    fn require_its_module(
        &self,
        project: &Path,
        file: &ProjectFile,
        log: &Path,
        show_tail: bool,
    ) -> Result<()> {
        let spec = format!("{}:olean", file.target());
        let res = self
            .lake(project)?
            .args(["query", "--json", &spec])
            .output()
            .context("cannot run lake")?;
        let query = Query {
            command: format!("lake query --json {spec}"),
            succeeded: res.status.success(),
            stdout: String::from_utf8_lossy(&res.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&res.stderr).into_owned(),
        };
        query.require_its_module(project, file, log, show_tail)
    }

    /// The modules `file` imports directly (`lean --deps`), by name. leanexport then exports
    /// their whole transitive closure.
    pub fn direct_imports(&self, project: &Path, file: &Path) -> Result<Vec<String>> {
        let lp = lean_path(project)?;
        let mut roots: Vec<PathBuf> = std::env::split_paths(&lp).collect();
        roots.push(self.bin.join("../lib/lean"));
        let roots: Vec<PathBuf> = roots.iter().filter_map(|r| r.canonicalize().ok()).collect();
        let res = Command::new(self.bin.join("lean"))
            .arg("--deps")
            .arg(file.canonicalize()?)
            .current_dir(project)
            .env("LEAN_PATH", &lp)
            .env("PATH", self.path_env()?)
            .output()
            .context("cannot run lean --deps")?;
        ensure!(
            res.status.success(),
            "`lean --deps {}` failed: {}",
            file.display(),
            String::from_utf8_lossy(&res.stderr).trim()
        );
        let mut out = Vec::new();
        for line in String::from_utf8(res.stdout)?
            .lines()
            .filter(|l| !l.trim().is_empty())
        {
            let olean = PathBuf::from(line.trim())
                .canonicalize()
                .with_context(|| format!("import `{line}` is not built"))?;
            let rel = roots
                .iter()
                .find_map(|r| olean.strip_prefix(r).ok())
                .with_context(|| format!("import `{line}` is outside LEAN_PATH"))?;
            out.push(module_name_of_relative(&rel.with_extension("lean"))?);
        }
        out.sort();
        out.dedup();
        ensure!(!out.is_empty(), "`{}` imports nothing", file.display());
        Ok(out)
    }

    /// `leanexport <modules> [-- <decls>]` into `out`. Without decls the whole environment of the
    /// modules is exported.
    pub fn export(
        &self,
        project: &Path,
        modules: &[String],
        decls: &[String],
        out: &Path,
    ) -> Result<()> {
        let file =
            File::create(out).with_context(|| format!("cannot create `{}`", out.display()))?;
        let mut cmd = Command::new(self.bin.join("leanexport"));
        cmd.args(modules);
        if !decls.is_empty() {
            cmd.arg("--").args(decls);
        }
        let res = cmd
            .current_dir(project)
            .env("PATH", self.path_env()?)
            .env("LEAN_PATH", lean_path(project)?)
            .stdout(file)
            .stderr(Stdio::piped())
            .output()
            .context("cannot run leanexport")?;
        if !res.status.success() {
            let err = String::from_utf8_lossy(&res.stderr);
            bail!("leanexport failed: {}{}", err.trim(), map_count_hint(&err));
        }
        Ok(())
    }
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
    dir: Option<String>,
    #[serde(rename = "subDir", default)]
    sub_dir: Option<String>,
    #[serde(default)]
    rev: Option<String>,
}

/// A lake dependency as `lake-manifest.json` lists it.
#[derive(Debug, PartialEq, Eq)]
pub struct Dependency {
    pub name: String,
    pub root: PathBuf,
    /// A `path` dependency: its content is pinned by no revision in the manifest.
    pub is_path: bool,
    /// Of a git dependency, the checkout of its repository: `root`, or the directory `root`
    /// is in for a package in a subdirectory.
    checkout: Option<PathBuf>,
    /// Of a git dependency, the commit the manifest pins.
    rev: Option<String>,
}

/// The project's lake dependencies, as `lake-manifest.json` lists them.
pub fn dependencies(project: &Path) -> Result<Vec<Dependency>> {
    let path = project.join("lake-manifest.json");
    if !path.is_file() {
        return Ok(vec![]);
    }
    parse_manifest(project, &std::fs::read_to_string(&path)?)
}

fn parse_manifest(project: &Path, text: &str) -> Result<Vec<Dependency>> {
    let m: Manifest = serde_json::from_str(text).context("lake-manifest.json")?;
    let pkgs = project.join(m.packages_dir.as_deref().unwrap_or(".lake/packages"));
    m.packages
        .into_iter()
        .map(|p| {
            let is_path = p.kind == "path";
            let (root, checkout) = if is_path {
                (
                    project.join(p.dir.context("path package without dir")?),
                    None,
                )
            } else {
                let base = pkgs.join(&p.name);
                let root = match p.sub_dir {
                    Some(s) => base.join(s),
                    None => base.clone(),
                };
                (root, Some(base))
            };
            Ok(Dependency {
                name: p.name,
                root,
                is_path,
                checkout,
                rev: p.rev.filter(|_| !is_path),
            })
        })
        .collect()
}

/// Hold the project's git dependencies to their repositories: refuse one whose repository
/// carries compiled files, and one whose checkout is not what the repository has at the
/// revision the manifest pins. A `path` dependency is a directory of the user's own, and is
/// taken as it is.
pub fn check_dependencies(project: &Path) -> Result<()> {
    for dep in dependencies(project)? {
        if let Some(checkout) = &dep.checkout {
            require_own_repository(&dep.name, checkout)?;
            refuse_tracked_compiled_files(&dep.name, checkout)?;
            refuse_local_changes(&dep.name, checkout, dep.rev.as_deref())?;
        }
    }
    Ok(())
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

/// A `lake query --json <file>:olean` that has run: the command as an error names it, and what
/// Lake did.
struct Query {
    command: String,
    succeeded: bool,
    stdout: String,
    stderr: String,
}

impl Query {
    /// Require that Lake answered with the `.olean` that `leanexport` reads for the module name
    /// of `file`. Lake's own output goes where the build's went, into `log`: it can quote the
    /// source, and reaches the terminal only if `show_tail`.
    fn require_its_module(
        &self,
        project: &Path,
        file: &ProjectFile,
        log: &Path,
        show_tail: bool,
    ) -> Result<()> {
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
        let built = match lake_olean(&self.stdout) {
            Ok(built) => built,
            Err(e) if show_tail => return Err(e),
            Err(_) => {
                std::fs::write(log, format!("{}{}", self.stdout, self.stderr))?;
                bail!(
                    "`{}` did not answer with one path; its output is in {} (private: it can \
                     quote your source)",
                    self.command,
                    log.display()
                );
            }
        };
        built_as_its_module(project, file, &built).refused_as(Kind::NotItsModule)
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

/// Lake's answer to `lake query --json <file>:olean`: one JSON string, the path of the
/// `.olean` it makes of that source file.
fn lake_olean(answer: &str) -> Result<PathBuf> {
    let path: String = serde_json::from_str(answer.trim())
        .with_context(|| format!("`lake query` answered `{}`, not one path", answer.trim()))?;
    ensure!(!path.is_empty(), "`lake query` answered with an empty path");
    Ok(PathBuf::from(path))
}

/// Require that `built`, the `.olean` Lake makes of the source `file`, is the file
/// `leanexport` reads for the module name `file` stands for.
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
         to `{}`, and the module is read from `{}`",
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

/// `LEAN_PATH` for the project and every dependency's build output.
fn lean_path(project: &Path) -> Result<OsString> {
    let mut dirs = vec![own_lib(project)];
    for dep in dependencies(project)? {
        dirs.push(dep.root.join(".lake/build/lib/lean"));
    }
    Ok(std::env::join_paths(dirs)?)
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
    fn the_olean_of_a_project_file_is_where_leanexport_reads_its_module() {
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

    #[test]
    fn lake_answers_a_query_with_one_json_string() {
        assert_eq!(
            lake_olean("\"/p/.lake/build/lib/lean/My/Challenge.olean\"\n").unwrap(),
            Path::new("/p/.lake/build/lib/lean/My/Challenge.olean")
        );
        // A path is read as JSON writes it.
        assert_eq!(
            lake_olean(r#""/p/a \"b\"/\u00e9.olean""#).unwrap(),
            Path::new("/p/a \"b\"/é.olean")
        );
        for bad in [
            "",
            "\"\"",
            "/p/Challenge.olean",
            "null",
            "[\"/p/Challenge.olean\"]",
            "\"/p/A.olean\"\n\"/p/B.olean\"\n",
            "\"/p/A.olean\" trailing",
        ] {
            assert!(lake_olean(bad).is_err(), "{bad}");
        }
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
            command: "lake query --json ./My/Challenge.lean:olean".to_string(),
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
            .require_its_module(dir.path(), &file, &log, true)
            .unwrap_err();
        assert_eq!(kind_of(&e), Kind::PublicBuild);
        let said = format!("{e:#}");
        assert!(
            said.starts_with("`lake query --json ./My/Challenge.lean:olean` failed (full log: "),
            "{said}"
        );
        assert!(said.contains("unknown identifier 'secret'"), "{said}");
        // The proof's build: its kind, and Lake's words in the log only.
        std::fs::remove_file(&log).unwrap();
        let e = failed
            .require_its_module(dir.path(), &file, &log, false)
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
        let e = odd
            .require_its_module(dir.path(), &file, &log, false)
            .unwrap_err();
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
        let e = odd
            .require_its_module(dir.path(), &file, &log, true)
            .unwrap_err();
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
            query(true, &format!("{json}\n"), "warning: replayed\n")
        };
        answer(&lib.join("My/Challenge.olean"))
            .require_its_module(&proj, &file, &log, false)
            .unwrap();
        let e = answer(&lib.join("Challenge.olean"))
            .require_its_module(&proj, &file, &log, false)
            .unwrap_err();
        assert_eq!(kind_of(&e), Kind::NotItsModule);
        assert!(!log.exists());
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

    #[test]
    fn manifest_packages() {
        let text = r#"{"version":"1.2.0","packagesDir":".lake/packages","packages":[
            {"type":"git","name":"mathlib","rev":"0f1e2d","subDir":null},
            {"type":"git","name":"sub","subDir":"lib"},
            {"type":"path","name":"local","dir":"../local"}]}"#;
        let p = Path::new("/proj");
        let deps = parse_manifest(p, text).unwrap();
        assert_eq!(
            deps[0],
            Dependency {
                name: "mathlib".to_string(),
                root: PathBuf::from("/proj/.lake/packages/mathlib"),
                is_path: false,
                checkout: Some(PathBuf::from("/proj/.lake/packages/mathlib")),
                rev: Some("0f1e2d".to_string()),
            }
        );
        // A package in a subdirectory of its repository: the checkout is the repository's.
        assert_eq!(deps[1].root, PathBuf::from("/proj/.lake/packages/sub/lib"));
        assert_eq!(
            deps[1].checkout,
            Some(PathBuf::from("/proj/.lake/packages/sub"))
        );
        assert_eq!(deps[1].rev, None);
        assert_eq!(deps[2].root, PathBuf::from("/proj/../local"));
        assert_eq!(deps[2].checkout, None);
        assert_eq!(
            deps.iter().map(|d| d.is_path).collect::<Vec<_>>(),
            [false, false, true]
        );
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
