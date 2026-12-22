//! The Lean side: the lake project, the pinned toolchain, `lake build` and the toolchain's own
//! `leanexport`.

use std::{
    ffi::OsString,
    fs::File,
    path::{Component, Path, PathBuf},
    process::{Command, Stdio},
};

use anyhow::{bail, ensure, Context, Result};
use serde::Deserialize;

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
pub fn check_toolchain_pin(contents: &str) -> Result<()> {
    let pin = contents.trim();
    ensure!(
        pin == LEAN_TOOLCHAIN,
        "lean-toolchain pins `{pin}`, but pico-lean supports only `{LEAN_TOOLCHAIN}` (its built-in \
         leanexport writes export format 3.1.0, the one the in-guest checker reads). Change the \
         project's lean-toolchain to `{LEAN_TOOLCHAIN}`"
    );
    Ok(())
}

/// Module name of `file` inside `project`: `A/B/C.lean` → `A.B.C`.
pub fn module_name(project: &Path, file: &Path) -> Result<String> {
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
    module_name_of_relative(rel)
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

pub fn module_name_of_relative(rel: &Path) -> Result<String> {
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
        check_toolchain_pin(&pin)?;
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

    /// `lake build <targets>`, output into `log`. The error quotes the log's tail only if
    /// `show_tail`: the log of a private build can contain private source.
    pub fn lake_build(
        &self,
        project: &Path,
        targets: &[String],
        log: &Path,
        show_tail: bool,
    ) -> Result<()> {
        let log_file = File::create(log)?;
        let status = Command::new(self.bin.join("lake"))
            .arg("build")
            .args(targets)
            .current_dir(project)
            .env("PATH", self.path_env()?)
            .stdout(log_file.try_clone()?)
            .stderr(log_file)
            .status()
            .context("cannot run lake")?;
        if !status.success() {
            ensure!(
                show_tail,
                "`lake build {}` failed; details in {} (private: it can quote your source)",
                targets.join(" "),
                log.display()
            );
            let text = std::fs::read_to_string(log).unwrap_or_default();
            let tail: Vec<&str> = text.lines().rev().take(20).collect();
            let tail: Vec<&str> = tail.into_iter().rev().collect();
            bail!(
                "`lake build {}` failed (full log: {}):\n{}",
                targets.join(" "),
                log.display(),
                tail.join("\n")
            );
        }
        Ok(())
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

/// `LEAN_PATH` for the project and every dependency's build output.
pub fn lean_path(project: &Path) -> Result<OsString> {
    let mut dirs = vec![project.join(".lake/build/lib/lean")];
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

/// `format.version` from an export's first (meta) line.
pub fn export_format(export: &[u8]) -> Result<String> {
    let first = export.split(|&b| b == b'\n').next().unwrap_or_default();
    let v: serde_json::Value = serde_json::from_slice(first).context("export has no meta line")?;
    v.pointer("/meta/format/version")
        .and_then(|s| s.as_str())
        .map(str::to_string)
        .context("export meta line has no format.version")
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
        assert_eq!(
            module_name(&proj, &proj.join("Sub/X.lean")).unwrap(),
            "Sub.X"
        );
        assert!(module_name(&proj, &dir.path().join("Out.lean")).is_err());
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

    #[test]
    fn meta_format() {
        let e = br#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.36.0"}}}
{"in":1}"#;
        assert_eq!(export_format(e).unwrap(), "3.1.0");
        assert!(export_format(b"{\"in\":1}\n").is_err());
    }
}
