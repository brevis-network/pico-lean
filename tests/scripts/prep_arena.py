#!/usr/bin/env python3
"""Prepare Lean Kernel Arena's frozen exports (data only; nothing is compiled) for the matrix.

Usage: python3 -I prep_arena.py <arena-tests-dir> <public-names-export>... --out <dir>

For every `<case>.yaml` with a `file:` next to it: copy the export with its meta format version set to
3.1.0 and `isReflexive: false` added to
every inductive type (the arena exports are 3.2.0, which the pinned nanoda refuses before looking at the
content; 3.2.0 replaces `isReflexive`, which nanoda parses but never reads, with flags the 3.1 parser ignores), and write one line to <dir>/cases.tsv:

  id  outcome  target  public-names-to-force(comma-separated or -)  source

`target` is the last theorem in the export, else its last declaration (`-` when it has none). The names to force are the
declarations whose display name also appears in the given exports of Lean core (they are public in our
tree, so the untrusted host would refuse them before the guest otherwise).
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from export_tool import names_of, decl_name_id  # noqa: E402


def down_inductive(line):
    """3.2 inductive type records drop `isReflexive` (3.1 requires it; nanoda parses but never reads it)."""
    if b'"inductive"' not in line:
        return line
    r = json.loads(line)
    for t in r["inductive"]["types"]:
        t.setdefault("isReflexive", False)
    return json.dumps(r, separators=(",", ":")).encode() + b"\n"


def decl_names(path):
    recs = [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]
    names = names_of(recs)
    out = []
    for r in recs:
        k, nid = decl_name_id(r)
        if k:
            out.append((k, names.get(nid, "")))
            if k == "inductive":
                for key in ("ctors", "recs", "types"):
                    for sub in r["inductive"].get(key, []):
                        out.append((key, names.get(sub["name"], "")))
    return recs, out


def main():
    args = sys.argv[1:]
    out = args[args.index("--out") + 1]
    args = args[: args.index("--out")]
    tests, publics = args[0], args[1:]
    public = set()
    for p in publics:
        public |= {n for _, n in decl_names(p)[1] if not n.startswith("Foo.")}
    os.makedirs(out, exist_ok=True)
    rows = []
    for root, _, files in os.walk(tests):
        for f in sorted(files):
            if not f.endswith(".yaml"):
                continue
            y = open(os.path.join(root, f)).read()
            m = re.search(r"^file:\s*(\S+)", y, re.M)
            o = re.search(r"^outcome:\s*(\S+)", y, re.M)
            if not m or not o:
                continue
            src = os.path.join(os.path.dirname(tests.rstrip("/")), m.group(1))
            if not src.endswith(".ndjson") or not os.path.exists(src):
                continue
            cid = os.path.basename(root) + "/" + f[:-5]
            data = open(src, "rb").read()           # bytes: some cases are invalid UTF-8 on purpose
            first, nl, rest = data.partition(b"\n")
            first = re.sub(rb'"format":\s*\{"version":\s*"[0-9.]+"\}', b'"format":{"version":"3.1.0"}', first)
            dst = os.path.join(out, cid.replace("/", "__") + ".ndjson")
            with open(dst, "wb") as fh:
                fh.write(first + nl + b"".join(down_inductive(l) for l in rest.splitlines(keepends=True)))
            try:
                _, decls = decl_names(dst)
            except Exception as e:  # malformed on purpose (e.g. invalid UTF-8 cases)
                rows.append((cid, o.group(1), "-", "-", src, f"unparsed: {type(e).__name__}"))
                continue
            thms = [n for k, n in decls if k == "thm"] or [n for k, n in decls if k not in ("ctors", "recs", "types")]
            force = sorted({n for _, n in decls if n in public})
            rows.append((cid, o.group(1), thms[-1] if thms else "-", ",".join(force) or "-", src, ""))
    with open(os.path.join(out, "cases.tsv"), "w", errors="backslashreplace") as fh:
        for r in rows:
            fh.write("\t".join(r) + "\n")
    print(f"{len(rows)} cases → {out}/cases.tsv")


if __name__ == "__main__":
    main()
