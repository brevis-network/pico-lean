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
        // A bare `Challenge.lean` that is the source of no module is read as a target name: the
        // library or the module `Challenge.lean` of any package.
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

/// A target of `lake build`, spelled so that Lake reads it in one way only. A bare name is no
/// such spelling: Lake takes it for a library or an executable of any package of the workspace,
/// a dependency's included, before it takes it for a module.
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
        let status = Command::new(self.bin.join("lake"))
            .arg("build")
            .args(targets.iter().map(LakeTarget::to_string))
            .current_dir(project)
            .env("PATH", self.path_env()?)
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
        let res = Command::new(self.bin.join("lake"))
            .args(["query", "--json", &spec])
            .current_dir(project)
            .env("PATH", self.path_env()?)
            .output()
            .context("cannot run lake")?;
        if !res.status.success() {
            // Lake's own output goes where the build's went: it can quote the source.
            let text = String::from_utf8_lossy(&res.stderr);
            std::fs::write(log, text.as_bytes())?;
            let command = format!("lake query --json {spec}");
            return Err(
                Kind::NotItsModule.of(lake_failed(&command, log, &text, show_tail)
                    .context(format!("Lake does not say what it builds `{file}` to"))),
            );
        }
        lake_olean(&String::from_utf8_lossy(&res.stdout))
            .and_then(|built| built_as_its_module(project, file, &built))
            .refused_as(Kind::NotItsModule)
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
}

/// A lake dependency as `lake-manifest.json` lists it.
#[derive(Debug, PartialEq, Eq)]
pub struct Dependency {
    pub root: PathBuf,
    /// A `path` dependency: its content is pinned by no revision in the manifest.
    pub is_path: bool,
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
            let root = if is_path {
                project.join(p.dir.context("path package without dir")?)
            } else {
                let base = pkgs.join(&p.name);
                match p.sub_dir {
                    Some(s) => base.join(s),
                    None => base,
                }
            };
            Ok(Dependency { root, is_path })
        })
        .collect()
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
            {"type":"git","name":"mathlib","subDir":null},
            {"type":"git","name":"sub","subDir":"lib"},
            {"type":"path","name":"local","dir":"../local"}]}"#;
        let p = Path::new("/proj");
        let deps = parse_manifest(p, text).unwrap();
        assert_eq!(
            deps[0],
            Dependency {
                root: PathBuf::from("/proj/.lake/packages/mathlib"),
                is_path: false,
            }
        );
        assert_eq!(deps[1].root, PathBuf::from("/proj/.lake/packages/sub/lib"));
        assert_eq!(deps[2].root, PathBuf::from("/proj/../local"));
        assert_eq!(
            deps.iter().map(|d| d.is_path).collect::<Vec<_>>(),
            [false, false, true]
        );
    }
}
