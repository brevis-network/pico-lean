#!/usr/bin/env python3
"""Recompute the public-environment roots recorded in roots.json; fail on any difference.

    python3 env-roots/check.py [--core] [NAME...]
    python3 env-roots/check.py --inputs-only
    python3 env-roots/check.py --entry NAME...
    python3 env-roots/check.py --self-test

Each selected entry is recomputed from a clean state: its example project is copied without
`.lake` into a work directory, its Lake packages are cloned there, Mathlib's cache is downloaded
there, and `pico-lean env-root` runs with an empty cache. The inputs the record names are compared
first (Lean toolchain and commit, package revisions, hashes of project-local files, the
Challenge's imports, command); an entry whose inputs differ fails without a recomputation. Then
the result is
compared (root, leaf count, root modules). Nothing is written into the checkout, and neither
pico-lean's nor Mathlib's cache in the home directory is read or written. With the default
`--libs cache`, Lake keeps its own defaults and can read a Lake artifact cache if the machine has
one.

The roots do not depend on the guest program, and the record holds no program id. They do depend
on the host code of the `pico-lean` that computes them (the digests, the tree builder, the
export), so reinstall `pico-lean` from this checkout first
(`cargo install --locked --path pico-lean`).

`--inputs-only` compares the record with the checkout and stops: toolchain pin, package
revisions, file hashes, the Challenge's imports, commands, the digest tags of the host code, and
an entry for every example. It needs no binary, no build and no network.

`--self-test` checks the reader of the Challenge's imports on a list of headers kept in this
file, and touches nothing else.

`--entry` prints each named entry as recomputed, ready to paste into roots.json, and compares
nothing. The entry must exist with its name, project, challenge, public_modules and the file
names of local_sources.

Needs elan with the pinned Lean toolchain, python3 and network access. `--core` takes about 3
minutes and 2 GB of memory. The whole record takes about 22 minutes, 24 GB of disk and 16 GB of
memory on a 124-core server, 7 to 9 minutes of it each of the two entries on all of Mathlib
(`elliptic-logarithm-search`, `ecdlp-sqrt12-search`); the other five take about 6 minutes there
(13 minutes when first recorded), 9 GB of disk and 5 GB of memory. On Linux, importing Mathlib
also needs vm.max_map_count well above 65530 (see README.md).
Without `--work` the work directory is a new one under the system's temporary directory (TMPDIR),
which some systems hold in memory. It is removed on success and stays behind otherwise, also
after an interrupt.

Exit status: 0 everything selected was reproduced; 1 a difference was found; 2 no difference was
found, but part of the check could not run.
See ARCHITECTURE.md, "The public-environment root", for what a root depends on.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FORMAT = 1
RECORD_FIELDS = ("toolchain", "lean_commit", "computed_by", "environments")
# Where the host code keeps the domain tags of the digests a root is made of.
DIGEST_SOURCES = ("guest/statement/src/merkle.rs", "guest/statement/src/canon.rs")
ENTRY_FIELDS = ("name", "project", "challenge", "public_modules", "modules", "packages",
                "local_sources", "leaves", "root", "command")
# What an entry must already hold for `--entry` to complete it.
STUB_FIELDS = ("name", "project", "challenge", "public_modules", "local_sources")


class Unusable(Exception):
    """Part of the check could not run: a missing tool, a failed command, an unreadable file."""


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def run(argv, cwd, log, env=None):
    """Run argv, append its output to `log`, return (stdout, stderr). Raises Unusable on failure."""
    try:
        p = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, text=True)
    except OSError as e:
        raise Unusable("cannot run `%s`: %s" % (argv[0], e))
    with open(log, "a") as f:
        f.write("$ %s\n%s%s" % (" ".join(argv), p.stdout, p.stderr))
    if p.returncode != 0:
        tail = "\n".join((p.stdout + p.stderr).strip().splitlines()[-15:])
        raise Unusable("`%s` failed with status %d (log: %s):\n%s"
                       % (" ".join(argv), p.returncode, log, tail))
    return p.stdout, p.stderr


def load_record(path, fields=ENTRY_FIELDS):
    try:
        with open(path) as f:
            record = json.load(f)
    except (OSError, ValueError) as e:
        raise Unusable("cannot read the record `%s`: %s" % (path, e))
    if not isinstance(record, dict) or record.get("format") != FORMAT:
        raise Unusable("`%s` is not a record of format %d" % (path, FORMAT))
    for field in RECORD_FIELDS:
        if field not in record:
            raise Unusable("the record lacks `%s`" % field)
    for env in record["environments"]:
        for field in fields:
            if field not in env:
                raise Unusable("entry `%s` lacks `%s`" % (env.get("name", "?"), field))
    return record


def command_of(env, packages):
    """The command the record must show for `env`."""
    parts = ["cd %s" % env["project"]]
    if "mathlib" in packages:
        parts.append("lake exe cache get")
    cmd = "pico-lean env-root --refresh-env %s" % env["challenge"]
    for m in env["public_modules"]:
        cmd += " --public-module %s" % m
    return " && ".join(parts + [cmd])


def manifest_revisions(project):
    """{package name: git revision} from lake-manifest.json; {} without one."""
    path = os.path.join(project, "lake-manifest.json")
    if not os.path.isfile(path):
        return {}
    with open(path) as f:
        manifest = json.load(f)
    revs = {}
    for p in manifest.get("packages", []):
        if p.get("type") != "git":
            # No revision pins a path dependency, so no record can name its content.
            revs[p["name"]] = "<%s dependency: not pinned>" % p.get("type")
        else:
            revs[p["name"]] = p["rev"]
    return revs


# One header item of a Lean file: `module`, `prelude`, or an import with its modifiers. A name is
# made of plain characters and of parts quoted with \u00ab and \u00bb.
HEADER = re.compile(r"\s*(?:(module|prelude)(?!\S)|(?:(?:public|meta)\s+)*import\s+"
                    r"(?:all\s+)?((?:\u00ab[^\u00bb]*\u00bb|[^\s\u00ab])+))")


def header_modules(text):
    """The modules a Lean file's header imports, with `Init` unless the file is a `prelude`.
    Lean's header is not line-based: comments are dropped first (block comments nest), then the
    items are matched one after the other until something else begins."""
    out, depth, i = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif depth and two == "-/":
            depth, i = depth - 1, i + 2
            out.append(" ")
        elif depth:
            i += 1
        elif two == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    text, pos, modules, prelude = "".join(out), 0, set(), False
    while True:
        m = HEADER.match(text, pos)
        if m is None:
            return modules if prelude else modules | {"Init"}
        pos, prelude = m.end(), prelude or m.group(1) == "prelude"
        if m.group(2):
            modules.add(m.group(2))


# Headers `--self-test` reads, each with the modules it imports.
HEADER_CASES = (
    ("", ["Init"]),
    ("theorem t : True := trivial\n", ["Init"]),
    ("import Std\n", ["Init", "Std"]),
    ("import\n  Std\n", ["Init", "Std"]),
    ("import Std import Lean\n", ["Init", "Lean", "Std"]),
    ("/- c -/ import Std\n", ["Init", "Std"]),
    ("/- a\n b -/\nimport Std\n", ["Init", "Std"]),
    ("import Std /- c -/\nimport Lean\n", ["Init", "Lean", "Std"]),
    ("/- outer /- import Hidden -/ still a comment -/\nimport Std\n", ["Init", "Std"]),
    ("import Std -- import Hidden\n", ["Init", "Std"]),
    ("-- import Hidden\nimport Std\n", ["Init", "Std"]),
    ("module\npublic import A.B\nmeta import C\nimport all D\npublic meta import E\n",
     ["A.B", "C", "D", "E", "Init"]),
    ("prelude\nimport Init.Core\n", ["Init.Core"]),
    ("import \u00aba b\u00bb.C\n", ["Init", "\u00aba b\u00bb.C"]),
    ("import Std\nopen Std\nimport Hidden\n", ["Init", "Std"]),
    ("import Std\n/-! doc -/\ndef x := 1\n", ["Init", "Std"]),
)


def self_test():
    """Check the header reader on HEADER_CASES. Returns the exit status."""
    bad = 0
    for text, expected in HEADER_CASES:
        found = sorted(header_modules(text))
        if found != sorted(expected):
            bad += 1
            print("FAIL  header %r\n      expected: %s\n      found:    %s"
                  % (text, json.dumps(sorted(expected)), json.dumps(found)))
    if bad:
        print("FAILED: the header reader is wrong for %d of %d headers" % (bad, len(HEADER_CASES)))
        return 1
    print("The header reader gives the expected imports for %d headers." % len(HEADER_CASES))
    return 0


def root_modules(env, project):
    """The root modules as the Challenge's header gives them, plus the entry's `public_modules`.
    `pico-lean` takes the list from `lean --deps`; this reads the header, which needs no Lean."""
    with open(os.path.join(project, env["challenge"]), encoding="utf-8") as f:
        return sorted(header_modules(f.read()) | set(env["public_modules"]))


def inputs_of(env, project):
    """What the project in `project` gives for the inputs an entry records, read from files only."""
    with open(os.path.join(project, "lean-toolchain")) as f:
        toolchain = f.read().strip()
    packages = manifest_revisions(project)
    sources = {}
    for rel in sorted(env["local_sources"]):
        path = os.path.join(project, rel)
        sources[rel] = sha256_file(path) if os.path.isfile(path) else "<missing>"
    return {"toolchain": toolchain, "packages": packages, "local_sources": sources,
            "imports": root_modules(env, project), "command": command_of(env, packages)}


def compare_inputs(env, record, found, diffs):
    for field, key, recorded in (
            ("lean-toolchain", "toolchain", record["toolchain"]),
            ("packages", "packages", env["packages"]),
            ("local_sources", "local_sources", env["local_sources"]),
            ("modules, from the Challenge's imports", "imports", env["modules"]),
            ("command", "command", env["command"])):
        if recorded != found[key]:
            diffs.append((field, recorded, found[key]))


def missing_digest_tags(record):
    """The recorded digest tags that the host code of this checkout no longer contains."""
    text = ""
    for rel in DIGEST_SOURCES:
        with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
            text += f.read()
    return [t for t in record["computed_by"]["digest_tags"] if 'b"%s\\0"' % t not in text]


def report_digest_tags(record):
    """Print a failure if the host code has other digest tags than the record. Returns its name."""
    missing = missing_digest_tags(record)
    if not missing:
        return []
    print("FAIL  digest tags\n      recorded: %s\n      found:    not in %s\n"
          "      The host computes other digests than the record was made with: recompute it."
          % (json.dumps(missing), ", ".join(DIGEST_SOURCES)))
    return ["digest tags"]


def recompute(env, record, args, work, fetched, diffs, compare=True):
    """Recompute one entry in a clean copy of its project.

    Differences go into `diffs` as they are found, so the caller still has them if a later step
    fails. With `compare`, an entry whose inputs differ is not recomputed. Returns the entry as
    found, or None if it was not recomputed.
    """
    name = env["name"]
    src = os.path.join(ROOT, env["project"])
    dst = os.path.join(work, "projects", name)
    cache = os.path.join(work, "pico-lean-cache", name)
    log = os.path.join(work, "logs", name + ".log")
    for d in (dst, cache):
        shutil.rmtree(d, ignore_errors=True)
    os.makedirs(cache, mode=0o700)  # pico-lean refuses a cache directory others can write to
    open(log, "w").close()
    if not os.path.isdir(src):
        raise Unusable("no project `%s`" % src)
    shutil.copytree(src, dst, symlinks=True,
                    ignore=shutil.ignore_patterns(".lake", "out", "pico-lean-out"))

    found = inputs_of(env, dst)
    if compare:
        compare_inputs(env, record, found, diffs)
        version, _ = run(["lean", "--version"], dst, log)
        commit = re.search(r"commit ([0-9a-f]{40})", version)
        commit = commit.group(1) if commit else version.strip()
        if commit != record["lean_commit"]:
            diffs.append(("lean commit", record["lean_commit"], commit))
        if diffs:
            return None

    # Children see the work directory's caches only. A source build is kept from the ways
    # Lake has of fetching a prebuilt module by itself: no prebuilt archive of a package
    # (LAKE_NO_CACHE), Lake's artifact cache off, and Mathlib's hook fetches nothing. A
    # package whose lakefile asks for its release by name is not covered: `pico-lean
    # --from-source` refuses that one.
    child_env = dict(os.environ, PICO_LEAN_CACHE=cache,
                     MATHLIB_CACHE_DIR=os.path.join(work, "mathlib-download"))
    if args.libs == "source":
        child_env.update(LAKE_NO_CACHE="true", LAKE_ARTIFACT_CACHE="false", LAKE_CACHE_DIR="",
                         MATHLIB_NO_CACHE_ON_UPDATE="1")

    packages = found["packages"]
    if packages:
        # Projects that pin the same revisions share one packages directory, so Mathlib is
        # fetched once. Lake builds each package inside its own directory there. Prebuilt and
        # source-built libraries never share one.
        pins = "\n".join("%s@%s" % kv for kv in sorted(packages.items()))
        shared = os.path.join(work, "packages",
                              "%s-%s" % (args.libs, hashlib.sha256(pins.encode()).hexdigest()[:16]))
        os.makedirs(shared, exist_ok=True)
        os.makedirs(os.path.join(dst, ".lake"))
        os.symlink(shared, os.path.join(dst, ".lake", "packages"))
        if args.libs == "cache" and "mathlib" in packages and shared not in fetched:
            run(["lake", "exe", "cache", "get"], dst, log, env=child_env)
        fetched.add(shared)

    argv = [args.pico_lean, "env-root", "--json", "--refresh-env", env["challenge"]]
    for m in env["public_modules"]:
        argv += ["--public-module", m]
    out, _ = run(argv, dst, log, env=child_env)
    try:
        result = json.loads(out)
        root, modules, leaves = result["root"], result["modules"], result["leaves"]
        if not re.fullmatch(r"0x[0-9a-f]{64}", root):
            raise ValueError("invalid root")
        if not isinstance(modules, list) or not all(isinstance(m, str) for m in modules):
            raise ValueError("invalid module list")
        if type(leaves) is not int or leaves < 0:
            raise ValueError("invalid leaf count")
    except (KeyError, TypeError, ValueError) as exc:
        raise Unusable("invalid `pico-lean env-root --json` output (log: %s): %s" % (log, exc)) from exc
    result = dict(env, modules=modules, packages=packages, local_sources=found["local_sources"],
                  leaves=leaves, root=root, command=found["command"])
    if compare:
        for field in ("root", "leaves", "modules"):
            if env[field] != result[field]:
                diffs.append((field, env[field], result[field]))
    order = ("name", "note") + ENTRY_FIELDS
    return {k: result[k] for k in order if k in result}


def examples_without_entry(record):
    """Example projects that no entry of the record covers."""
    covered = set(e["project"] for e in record["environments"])
    missing = []
    root = os.path.join(ROOT, "examples")
    for d in sorted(os.listdir(root)) if os.path.isdir(root) else []:
        lakefiles = (os.path.join(root, d, f) for f in ("lakefile.lean", "lakefile.toml"))
        if any(os.path.isfile(f) for f in lakefiles) and "examples/" + d not in covered:
            missing.append("examples/" + d)
    return missing


def print_diffs(diffs):
    for field, recorded, found in diffs:
        print("      %s\n        recorded: %s\n        found:    %s"
              % (field, json.dumps(recorded), json.dumps(found)))


def check_inputs_only(record, envs, whole):
    """Compare the record with the checkout, reading files only. Returns the exit status."""
    failed, unusable = report_digest_tags(record), []
    for project in examples_without_entry(record) if whole else []:
        print("FAIL  %s has no entry in the record" % project)
        failed.append(project)
    for env in envs:
        diffs = []
        try:
            compare_inputs(env, record, inputs_of(env, os.path.join(ROOT, env["project"])),
                           diffs)
        except Exception as e:  # a missing file or a malformed manifest must not stop the others
            print("ERROR %s: could not run: %s: %s" % (env["name"], type(e).__name__, e))
            unusable.append(env["name"])
        if diffs:
            failed.append(env["name"])
            print("FAIL  %s" % env["name"])
            print_diffs(diffs)
        elif env["name"] not in unusable:
            print("ok    %s" % env["name"])
    print()
    if failed:
        print("FAILED: the record differs from the checkout: %s" % ", ".join(failed))
    if unusable:
        print("NOT CHECKED: %s" % ", ".join(unusable))
    if not failed and not unusable:
        print("The recorded inputs of %d entries match the checkout. No root was recomputed."
              % len(envs))
    return 1 if failed else 2 if unusable else 0


def main():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("names", nargs="*", metavar="NAME",
                    help="only these entries (names as in roots.json)")
    ap.add_argument("--core", action="store_true",
                    help="only the entries without Lake packages")
    ap.add_argument("--inputs-only", action="store_true",
                    help="compare the recorded inputs with the checkout; recompute nothing")
    ap.add_argument("--entry", action="store_true",
                    help="print the named entries as recomputed; compare nothing")
    ap.add_argument("--self-test", action="store_true",
                    help="check the reader of import lines on the headers kept in this file")
    ap.add_argument("--pico-lean", default=os.environ.get("PL", "pico-lean"), metavar="BIN",
                    help="the pico-lean binary [default: $PL, else pico-lean on PATH]")
    ap.add_argument("--work", metavar="DIR",
                    help="work directory, kept afterwards. Project copies and pico-lean caches "
                         "in it are replaced; packages and Mathlib downloads of an earlier run "
                         "are reused, so delete DIR for a clean run [default: a new directory "
                         "under TMPDIR, removed on success]")
    ap.add_argument("--libs", choices=["cache", "source"], default="cache",
                    help="cache: fetch Mathlib's prebuilt .olean files with `lake exe cache "
                         "get`, as the record did (default). source: build every library from "
                         "source, with Lake's artifact cache off (about 14 minutes on 32 "
                         "cores for the EthLib entry, which reaches about 1,800 Mathlib "
                         "modules; the two entries on all of Mathlib build all of it)")
    ap.add_argument("--record", default=os.path.join(HERE, "roots.json"), metavar="FILE",
                    help="another record of the same format; its project paths are relative "
                         "to the repository root")
    args = ap.parse_args()
    sys.stdout.reconfigure(line_buffering=True)  # progress shows up when stdout is a file
    if args.self_test:
        return self_test()

    try:
        record = load_record(args.record, STUB_FIELDS if args.entry else ENTRY_FIELDS)
    except Unusable as e:
        print("error: %s" % e)
        return 2
    everything = record["environments"]
    known = [e["name"] for e in everything]
    for n in args.names:
        if n not in known:
            print("error: no entry `%s` in the record (have: %s)" % (n, ", ".join(known)))
            return 2
    for e in everything:
        if args.core and e["name"] in args.names and e.get("packages"):
            print("error: --core excludes `%s`, which has Lake packages" % e["name"])
            return 2
    envs = [e for e in everything
            if (not args.names or e["name"] in args.names)
            and not (args.core and e.get("packages"))]
    if args.entry and not args.names:
        print("error: --entry needs the names of the entries to print")
        return 2
    if not envs:
        print("error: nothing selected")
        return 2
    print("record:    %s" % args.record)

    if args.inputs_only:
        return check_inputs_only(record, envs, whole=not args.names)

    which = shutil.which(args.pico_lean)
    if which is None:
        print("error: no pico-lean binary `%s`; pass --pico-lean or set PL" % args.pico_lean)
        return 2
    args.pico_lean = os.path.abspath(which)

    # `lake exe cache get` opens thousands of files at once.
    try:
        import resource
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        want = 65536 if hard == resource.RLIM_INFINITY else min(hard, 65536)
        if soft < want:
            resource.setrlimit(resource.RLIMIT_NOFILE, (want, hard))
    except (ImportError, ValueError, OSError):
        pass

    work = os.path.abspath(args.work or tempfile.mkdtemp(prefix="pico-lean-env-roots-"))
    os.makedirs(os.path.join(work, "logs"), exist_ok=True)
    print("pico-lean: %s" % args.pico_lean)
    print("work:      %s (libraries: %s)" % (work, args.libs))

    failed, unusable = [], []
    if not args.entry:
        failed = report_digest_tags(record)
    if not args.entry and not args.names:
        for project in examples_without_entry(record):
            failed.append(project)
            print("\nFAIL  %s has no entry in the record" % project)

    fetched, began = set(), time.time()
    for env in envs:
        start = time.time()
        shown = env.get("command", "(command to be recomputed)")
        if args.libs == "source":
            shown = shown.replace("lake exe cache get && ", "")
        print("\n...   %s: %s" % (env["name"], shown))
        diffs, error, result = [], None, None
        try:
            result = recompute(env, record, args, work, fetched, diffs, compare=not args.entry)
        except Unusable as e:
            error = str(e)
        except Exception as e:  # report it for this entry and go on with the others
            error = "%s: %s" % (type(e).__name__, e)
        secs = time.time() - start
        if diffs:
            failed.append(env["name"])
            print("FAIL  %s (%d s)" % (env["name"], secs))
            print_diffs(diffs)
            if error:
                print("      and the check could not go on: %s" % error)
            elif result is None:
                print("      The inputs differ, so the root was not recomputed.")
        elif error:
            unusable.append(env["name"])
            print("ERROR %s: could not run: %s" % (env["name"], error))
        elif args.entry:
            print(json.dumps(result, indent=2, ensure_ascii=False))
        else:
            print("ok    %s  %s  %d leaves  (%d s)"
                  % (env["name"], env["root"], env["leaves"], secs))

    print()
    if failed or unusable:
        if failed:
            print("FAILED: differs from the record: %s" % ", ".join(failed))
        if unusable:
            print("NOT CHECKED: %s" % ", ".join(unusable))
        print("Logs and project copies are kept in %s" % work)
        return 1 if failed else 2
    if args.entry:
        print("Printed %d entr%s as recomputed. Nothing was compared."
              % (len(envs), "y" if len(envs) == 1 else "ies"))
    elif len(envs) == len(everything):
        print("All %d recorded roots reproduced in %d s." % (len(envs), time.time() - began))
    else:
        print("Reproduced the %d selected of the %d recorded roots in %d s."
              % (len(envs), len(everything), time.time() - began))
    if args.work is None:
        shutil.rmtree(work, ignore_errors=True)
    return 0


if __name__ == "__main__":
    try:
        status = main()
    except KeyboardInterrupt:
        print("\ninterrupted; the work directory is left behind")
        status = 2
    except Exception as e:  # never a traceback with exit 1, which means "a difference"
        print("error: could not run: %s: %s" % (type(e).__name__, e))
        status = 2
    sys.exit(status)
