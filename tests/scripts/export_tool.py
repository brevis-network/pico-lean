#!/usr/bin/env python3
"""List and corrupt Lean export (NDJSON, format 3.1.x) files for the negative tests.

Run with `python3 -I`. Every mutation reads IN, writes OUT, and touches nothing else.

  list IN [--grep S]                       kind and full name of every declaration record
  swap-value IN OUT --decl N --from M      N's value := M's value expression (thm/def/opaque)
  value-to-type IN OUT --decl N            N's value := N's own type expression (ill-typed proof)
  drop-decl IN OUT --decl N                remove N's declaration record
  retag-axiom IN OUT --decl N              turn theorem N into an axiom with the same type
  rename IN OUT --name N --to NEW [--atomic]
                                           rename name N (the name record itself, so every reference
                                           follows); NEW's prefix must already be a name defined
                                           earlier; --atomic makes NEW one component ("A.B" unsplit)
  dup-decl IN OUT --decl N                 repeat N's declaration record right after itself
  add-recursor IN OUT --block T            add a second recursor (copy of T.rec) to T's inductive block
  add-ctor IN OUT --block T                add a nullary constructor to T's inductive block
  bvar-thm IN OUT --like N                 append theorem `evilBvar` (type of N) whose value is bvar 65535
  deep-thm IN OUT --like N --depth D       append theorem `evilDeep` (type of N) whose value nests D lambdas
  craft-unsafe IN OUT --decl N [--flag unsafe|safe]
                                           add a hand-written `unsafeCast` axiom record and set
                                           N's value := @unsafeCast True <type of N> True.intro
"""
import argparse
import json
import sys

DECL_KINDS = ("axiom", "def", "thm", "opaque", "quot", "inductive")


def load(path):
    with open(path) as f:
        return [json.loads(line) for line in f if line.strip()]


def save(path, recs):
    with open(path, "w") as f:
        for r in recs:
            f.write(json.dumps(r, separators=(",", ":"), ensure_ascii=False) + "\n")


def names_of(recs):
    names = {0: ""}
    for r in recs:
        if "in" in r:
            v = r["str"] if "str" in r else r["num"]
            part = v["str"] if "str" in v else str(v["i"])
            pre = names[v["pre"]]
            names[r["in"]] = f"{pre}.{part}" if pre else part
    return names


def decl_name_id(r):
    for k in DECL_KINDS:
        if k in r:
            body = r[k]
            if k == "inductive":
                # inductive blocks carry `types`; report the first type's name
                types = body.get("types") or []
                return k, (types[0].get("name") if types else None)
            return k, body.get("name")
    return None, None


def find_decl(recs, names, full):
    for i, r in enumerate(recs):
        k, nid = decl_name_id(r)
        if k and nid is not None and names.get(nid) == full:
            return i, k
    sys.exit(f"declaration not found: {full}")


def cmd_list(a):
    recs = load(a.input)
    names = names_of(recs)
    for r in recs:
        k, nid = decl_name_id(r)
        if k:
            n = names.get(nid, f"<id {nid}>")
            if not a.grep or a.grep in n:
                print(f"{k:9} {n}")


def cmd_swap_value(a):
    recs = load(a.input)
    names = names_of(recs)
    i, k = find_decl(recs, names, a.decl)
    j, k2 = find_decl(recs, names, a.src)
    if "value" not in recs[i][k] or "value" not in recs[j][k2]:
        sys.exit("both declarations need a value")
    recs[i][k]["value"] = recs[j][k2]["value"]
    save(a.output, recs)


def cmd_value_to_type(a):
    recs = load(a.input)
    names = names_of(recs)
    i, k = find_decl(recs, names, a.decl)
    recs[i][k]["value"] = recs[i][k]["type"]
    save(a.output, recs)


def cmd_drop(a):
    recs = load(a.input)
    names = names_of(recs)
    i, _ = find_decl(recs, names, a.decl)
    del recs[i]
    save(a.output, recs)


def cmd_retag(a):
    recs = load(a.input)
    names = names_of(recs)
    i, k = find_decl(recs, names, a.decl)
    if k != "thm":
        sys.exit(f"{a.decl} is a {k}, not a thm")
    b = recs[i][k]
    recs[i] = {"axiom": {"isUnsafe": False, "levelParams": b["levelParams"], "name": b["name"], "type": b["type"]}}
    save(a.output, recs)


def cmd_rename(a):
    recs = load(a.input)
    names = names_of(recs)
    if a.to in names.values() and not a.atomic:
        sys.exit(f"{a.to} already names something in this export; pick a name it does not contain")
    by_full = {v: k for k, v in names.items()}
    if a.name not in by_full:
        sys.exit(f"name not found: {a.name}")
    nid = by_full[a.name]
    pre, _, last = ("", "", a.to) if a.atomic else a.to.rpartition(".")
    by_name = {v: k for k, v in names.items()}
    if pre not in by_name:
        sys.exit(f"prefix {pre!r} is not a name in this export")
    pid = by_name[pre]
    # The prefix record must precede the renamed record.
    pos = {r["in"]: n for n, r in enumerate(recs) if "in" in r}
    if pid and pos[pid] > pos[nid]:
        sys.exit(f"prefix {pre!r} is defined after {a.decl}'s name record")
    recs[pos[nid]] = {"in": nid, "str": {"pre": pid, "str": last}}
    save(a.output, recs)


def next_ids(recs):
    n = max([r["in"] for r in recs if "in" in r] + [0]) + 1
    e = max([r["ie"] for r in recs if "ie" in r] + [-1]) + 1
    return n, e


def find_block(recs, names, tname):
    for i, r in enumerate(recs):
        if "inductive" in r and any(names.get(t["name"]) == tname for t in r["inductive"]["types"]):
            return i
    sys.exit(f"inductive block not found: {tname}")


def spare_name_before(recs, names, limit):
    """A name id defined before line `limit`, single-component, never a declaration name, a
    prefix, or a universe parameter: renaming it only changes binder names."""
    used = set()
    for r in recs:
        if "in" in r:
            used.add((r["str"] if "str" in r else r["num"])["pre"])
        if "il" in r and "param" in r:
            used.add(r["param"])
        k, nid = decl_name_id(r)
        if k:
            used.add(nid)
            body = r[k]
            for key in ("ctors", "recs", "types"):
                for sub in body.get(key, []) if isinstance(body, dict) else []:
                    used.add(sub.get("name"))
            for p in (body.get("levelParams", []) if isinstance(body, dict) else []):
                used.add(p)
    for n, r in enumerate(recs[:limit]):
        if "in" in r and "str" in r and r["str"]["pre"] == 0 and r["in"] not in used:
            return n, r["in"]
    sys.exit("no spare binder name before the block")


def cmd_dup(a):
    recs = load(a.input)
    i, _ = find_decl(recs, names_of(recs), a.decl)
    recs.insert(i + 1, json.loads(json.dumps(recs[i])))
    save(a.output, recs)


def cmd_add_member(a, kind):
    recs = load(a.input)
    names = names_of(recs)
    b = find_block(recs, names, a.block)
    line, nid = spare_name_before(recs, names, b)
    recs[line] = {"in": nid, "str": {"pre": 0, "str": "evilRec" if kind == "rec" else "evilCtor"}}
    blk = recs[b]["inductive"]
    if kind == "rec":
        rec = json.loads(json.dumps(blk["recs"][0]))
        rec["name"] = nid
        blk["recs"].append(rec)
    else:
        t = blk["types"][0]
        if t["numIndices"] or t["numParams"]:
            sys.exit("add-ctor supports only parameterless, index-free types")
        tyexpr = next(r["ie"] for r in recs if "const" in r and r["const"]["name"] == t["name"] and r["const"]["us"] == [])
        blk["ctors"].append({"cidx": len(blk["ctors"]), "induct": t["name"], "isUnsafe": False, "levelParams": t["levelParams"],
                             "name": nid, "numFields": 0, "numParams": 0, "type": tyexpr})
        t["ctors"].append(nid)
    save(a.output, recs)


def append_thm(recs, nid, eid_name, ty, value):
    recs.append({"in": nid, "str": {"pre": 0, "str": eid_name}})
    recs.append({"thm": {"all": [nid], "levelParams": [], "name": nid, "type": ty, "value": value}})


def cmd_bvar(a):
    recs = load(a.input)
    names = names_of(recs)
    i, k = find_decl(recs, names, a.like)
    n, e = next_ids(recs)
    recs.append({"bvar": 65535, "ie": e})
    append_thm(recs, n, "evilBvar", recs[i][k]["type"], e)
    save(a.output, recs)


def cmd_deep(a):
    recs = load(a.input)
    names = names_of(recs)
    i, k = find_decl(recs, names, a.like)
    by_full = {v: k for k, v in names.items()}
    nat = next(r["ie"] for r in recs if "const" in r and r["const"]["name"] == by_full["Nat"] and r["const"]["us"] == [])
    n, e = next_ids(recs)
    prev = nat
    for d in range(a.depth):
        recs.append({"ie": e, "lam": {"binderInfo": "default", "body": prev, "name": 0, "type": nat}})
        prev, e = e, e + 1
    append_thm(recs, n, "evilDeep", recs[i][k]["type"], prev)
    save(a.output, recs)


def cmd_unsafe(a):
    """leanexport drops unsafe declarations, so the attacker writes `unsafeCast` by hand: an axiom
    record `unsafeCast.{u,v} : {α : Sort u} → {β : Sort v} → α → β` (isUnsafe as --flag says),
    then points the target's value at `@unsafeCast True <type> True.intro`."""
    recs = load(a.input)
    names = names_of(recs)
    by_full = {v: k for k, v in names.items()}
    for need in ("True", "True.intro"):
        if need not in by_full:
            sys.exit(f"{need} is not in this export")
    if "unsafeCast" in by_full:
        sys.exit("unsafeCast already in this export")
    i, k = find_decl(recs, names, a.decl)
    n, e = next_ids(recs)
    lv = max([r["il"] for r in recs if "il" in r] + [0]) + 1
    out = []
    ids = {}
    for nm in ("unsafeCast", "u", "v"):
        if nm in by_full and nm != "unsafeCast":
            ids[nm] = by_full[nm]
        else:
            out.append({"in": n, "str": {"pre": 0, "str": nm}}); ids[nm] = n; n += 1
    lvl = {}
    for nm in ("u", "v"):
        have = [r["il"] for r in recs if "il" in r and r.get("param") == ids[nm]]
        if have:
            lvl[nm] = have[0]
        else:
            out.append({"il": lv, "param": ids[nm]}); lvl[nm] = lv; lv += 1
    lu, lvv = lvl["u"], lvl["v"]

    seen = {json.dumps({k: v for k, v in r.items() if k != "ie"}, sort_keys=True): r["ie"] for r in recs if "ie" in r}

    def ex(body):
        nonlocal e
        key = json.dumps(body, sort_keys=True)
        if key in seen:
            return seen[key]
        body["ie"] = e; out.append(body); seen[key] = e; e += 1
        return e - 1
    su = ex({"sort": lu}); sv = ex({"sort": lvv})
    b1 = ex({"bvar": 1})
    f3 = ex({"forallE": {"binderInfo": "default", "body": b1, "name": 0, "type": b1}})
    f2 = ex({"forallE": {"binderInfo": "implicit", "body": f3, "name": 0, "type": sv}})
    f1 = ex({"forallE": {"binderInfo": "implicit", "body": f2, "name": 0, "type": su}})
    out.append({"axiom": {"isUnsafe": a.flag == "unsafe", "levelParams": [ids["u"], ids["v"]], "name": ids["unsafeCast"], "type": f1}})
    uc = ex({"const": {"name": ids["unsafeCast"], "us": [0, 0]}})
    tt = ex({"const": {"name": by_full["True"], "us": []}})
    ti = ex({"const": {"name": by_full["True.intro"], "us": []}})
    a1 = ex({"app": {"arg": tt, "fn": uc}})
    a2 = ex({"app": {"arg": recs[i][k]["type"], "fn": a1}})
    a3 = ex({"app": {"arg": ti, "fn": a2}})
    target = recs.pop(i)
    target[k]["value"] = a3
    recs.extend(out)
    recs.append(target)
    save(a.output, recs)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="cmd", required=True)
    q = s.add_parser("list"); q.add_argument("input"); q.add_argument("--grep"); q.set_defaults(f=cmd_list)
    for name, f in (("swap-value", cmd_swap_value), ("value-to-type", cmd_value_to_type), ("drop-decl", cmd_drop),
                    ("retag-axiom", cmd_retag), ("dup-decl", cmd_dup), ("craft-unsafe", cmd_unsafe)):
        q = s.add_parser(name); q.add_argument("input"); q.add_argument("output"); q.add_argument("--decl", required=True)
        if name == "swap-value":
            q.add_argument("--from", dest="src", required=True)
        if name == "craft-unsafe":
            q.add_argument("--flag", choices=["unsafe", "safe"], default="unsafe")
        q.set_defaults(f=f)
    q = s.add_parser("rename"); q.add_argument("input"); q.add_argument("output")
    q.add_argument("--name", required=True); q.add_argument("--to", required=True); q.add_argument("--atomic", action="store_true")
    q.set_defaults(f=cmd_rename)
    for name, kind in (("add-recursor", "rec"), ("add-ctor", "ctor")):
        q = s.add_parser(name); q.add_argument("input"); q.add_argument("output"); q.add_argument("--block", required=True)
        q.set_defaults(f=lambda a, kind=kind: cmd_add_member(a, kind))
    q = s.add_parser("bvar-thm"); q.add_argument("input"); q.add_argument("output"); q.add_argument("--like", required=True)
    q.set_defaults(f=cmd_bvar)
    q = s.add_parser("deep-thm"); q.add_argument("input"); q.add_argument("output"); q.add_argument("--like", required=True)
    q.add_argument("--depth", type=int, required=True); q.set_defaults(f=cmd_deep)
    a = p.parse_args()
    a.f(a)


if __name__ == "__main__":
    main()
