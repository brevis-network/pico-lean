//! The public environment (host side): building the Merkle tree from a full export, and pruning a
//! prover's full-closure export down to what the guest needs.
//!
//! A unit is one declaration or one whole inductive record ([`Analysis`]); every member name is a
//! leaf carrying the unit digest and `axioms_ok`, so a block loads only whole and exactly as
//! published, and non-membership of any member name is two path-adjacent leaves.
//! `axioms_ok` is the unit's transitive closure, proofs included, computed here with full bodies;
//! whitelist entries match on the axiom's declaration digest, which binds its structured
//! name and type. Unclean leaves stay in the tree so their names cannot be redefined
//! privately, but the guest never loads them. Unsafe and partial records never enter.
//! Theorem leaves bind the type only.
//!
//! The guest-side checks are [`verify_membership`] / [`verify_non_membership`] (sha2 only).

use std::collections::{HashMap, HashSet};

use serde_json::Value;

use crate::canon::{name_key_of_str, parse_export, strip_unsafe, Analysis, Kind};
pub use crate::merkle::{
    verify_membership, verify_non_membership, EnvLeaf, MembershipProof, NeighborProof, NonMembershipProof,
    PublicEnvTree,
};
use crate::{AxiomSpec, Error, PublicWitness, DEFAULT_AXIOMS, KERNEL_NAMES, NEVER_ADMITTED};

// ---------------------------------------------------------------------------------------------
// Building the tree.

#[derive(Debug, Clone, Default)]
pub struct BuildStats {
    pub decls: usize,
    pub units: usize,
    pub inductive_units: usize,
    pub leaves: u64,
    pub unsafe_records_dropped: usize,
    /// Units whose closure leaves the whitelist: (member names, offending axioms / missing names).
    pub unclean_units: Vec<(Vec<String>, Vec<String>)>,
    pub unclean_decls: usize,
    /// Kernel-special names that are absent or unclean.
    pub missing_kernel_names: Vec<String>,
}

pub struct PublicEnv {
    pub tree: PublicEnvTree,
    pub whitelist: Vec<AxiomSpec>,
    pub stats: BuildStats,
}

/// The public environment of a full export (with bodies), default whitelist taken from the
/// export itself. Fails unless every kernel-special name is a clean leaf.
pub fn build_public_env(export_ndjson_with_bodies: &[u8]) -> Result<PublicEnvTree, Error> {
    Ok(build_public_env_with(export_ndjson_with_bodies, None, true)?.tree)
}

/// `whitelist = None`: `DEFAULT_AXIOMS` as declared in the export. `strict`: require every
/// [`KERNEL_NAMES`] entry to be a clean leaf (off only for small test exports).
pub fn build_public_env_with(
    export_ndjson_with_bodies: &[u8],
    whitelist: Option<&[AxiomSpec]>,
    strict: bool,
) -> Result<PublicEnv, Error> {
    let (safe, unsafe_records_dropped) = strip_unsafe(export_ndjson_with_bodies)?;
    let ef = parse_export(&safe)?;
    drop(safe);
    let a = Analysis::new(&ef)?;
    drop(ef);
    let whitelist = match whitelist {
        Some(w) => w.to_vec(),
        None if strict => whitelist_of(&a, &DEFAULT_AXIOMS)?,
        // Small closure exports may not declare all three.
        None => {
            let present: Vec<&str> =
                DEFAULT_AXIOMS.iter().copied().filter(|n| a.find_key(&name_key_of_str(n)).is_some()).collect();
            whitelist_of(&a, &present)?
        }
    };
    let clean = a.axiom_clean_units(&whitelist);
    let mut stats = BuildStats {
        decls: a.keys.len(),
        units: a.units.len(),
        inductive_units: a.units.iter().filter(|u| u.1 - u.0 > 1 || a.kinds[u.0] == Kind::Inductive).count(),
        unsafe_records_dropped,
        ..Default::default()
    };
    let mut leaves = Vec::with_capacity(a.keys.len());
    for (u, &(s, e, digest)) in a.units.iter().enumerate() {
        if !clean[u] {
            stats.unclean_decls += e - s;
            stats.unclean_units.push((a.names[s..e].to_vec(), bad_roots(&a, &whitelist, u)));
        }
        for i in s..e {
            leaves.push(EnvLeaf { name: a.names[i].clone(), key: a.keys[i].clone(), digest, axioms_ok: clean[u] });
        }
    }
    for k in KERNEL_NAMES {
        if !a.find_key(&name_key_of_str(k)).is_some_and(|i| clean[a.unit_of[i]]) {
            stats.missing_kernel_names.push(k.to_string());
        }
    }
    if strict && !stats.missing_kernel_names.is_empty() {
        return Err(Error::Policy(format!(
            "kernel-special names absent or unclean in the public environment: {:?}",
            stats.missing_kernel_names
        )));
    }
    let tree = PublicEnvTree::new(leaves)?;
    stats.leaves = tree.len();
    Ok(PublicEnv { tree, whitelist, stats })
}

/// AxiomSpecs of the named axioms as declared in an analysed export.
pub fn whitelist_of(a: &Analysis, names: &[&str]) -> Result<Vec<AxiomSpec>, Error> {
    names
        .iter()
        .map(|n| {
            let i = a.find_key(&name_key_of_str(n)).ok_or_else(|| Error::Policy(format!("axiom {n} not in export")))?;
            if a.kinds[i] != Kind::Axiom {
                return Err(Error::Policy(format!("{n} is not an axiom")));
            }
            Ok(AxiomSpec { name: n.to_string(), digest: a.decl_digests[i] })
        })
        .collect()
}

fn unit_deps(a: &Analysis, u: usize, with_proofs: bool) -> (Vec<usize>, bool) {
    let (s, e, _) = a.units[u];
    let mut out = Vec::new();
    let mut missing = false;
    for m in s..e {
        let proofs: &[Option<usize>] = if with_proofs { &a.proof_deps[m] } else { &[] };
        for d in a.type_deps[m].iter().chain(&a.meaning_deps[m]).chain(proofs) {
            match d {
                Some(d) if a.unit_of[*d] != u => out.push(a.unit_of[*d]),
                Some(_) => {}
                None => missing = true,
            }
        }
    }
    out.sort_unstable();
    out.dedup();
    (out, missing)
}

/// The non-whitelisted axioms (and `missing` / forward references) an unclean unit reaches.
fn bad_roots(a: &Analysis, whitelist: &[AxiomSpec], u: usize) -> Vec<String> {
    let allowed: HashSet<_> = whitelist.iter().filter(|w| w.name != NEVER_ADMITTED).map(|w| w.digest).collect();
    let mut seen = HashSet::new();
    let mut stack = vec![u];
    let mut out = Vec::new();
    while let Some(x) = stack.pop() {
        if !seen.insert(x) {
            continue;
        }
        let (s, e, _) = a.units[x];
        for m in s..e {
            if a.kinds[m] == Kind::Axiom && !allowed.contains(&a.decl_digests[m]) {
                out.push(a.names[m].clone());
            }
        }
        let (deps, missing) = unit_deps(a, x, true);
        if missing {
            out.push(format!("<missing constant, referenced from {}>", a.names[s]));
        }
        for d in deps {
            if a.units[d].0 > s {
                out.push(format!("<forward reference from {}>", a.names[s]));
            }
            stack.push(d);
        }
    }
    out.sort();
    out.dedup();
    out
}

// ---------------------------------------------------------------------------------------------
// Pruning a full-closure export for the guest (untrusted host code; the guest re-verifies).

#[derive(Debug, Clone, Default)]
pub struct PruneStats {
    pub input_bytes: usize,
    pub output_bytes: usize,
    pub input_decls: usize,
    pub private_units: usize,
    pub private_decls: usize,
    pub public_units: usize,
    pub public_decls: usize,
    pub public_theorems_stripped: usize,
}

pub struct Pruned {
    pub export: Vec<u8>,
    pub witness: PublicWitness,
    pub stats: PruneStats,
}

/// Keep every private unit with everything checking it needs; of the public units keep only what
/// stating them needs (types, definition values, inductive structure). A kept public theorem's
/// value is replaced by its own type: a placeholder, since the guest loads public theorems as
/// axioms of their type. Kernel-special names present in the export are kept. Names, levels and
/// expressions are renumbered densely in original order. The witness has one entry per member
/// name of every kept unit.
pub fn prune_for_guest(full_closure_export: &[u8], tree: &PublicEnvTree) -> Result<Pruned, Error> {
    if crate::canon::has_unsafe_marker(full_closure_export) {
        return Err(Error::Policy("export has unsafe/partial declarations".into()));
    }
    let ef = parse_export(full_closure_export)?;
    let a = Analysis::new(&ef)?;
    drop(ef);

    let n = a.units.len();
    let mut public = vec![false; n];
    for (u, &(s, e, digest)) in a.units.iter().enumerate() {
        let mut hits = 0;
        for i in s..e {
            if let Some(l) = tree.get(&a.keys[i]) {
                if l.digest != digest || !l.axioms_ok {
                    let why = if l.digest != digest { "differs from the published unit" } else { "is published as not axiom-clean" };
                    return Err(Error::Policy(format!("{} is a public name but this export's unit {why}", a.names[i])));
                }
                hits += 1;
            }
        }
        if hits == e - s {
            public[u] = true;
        } else if hits != 0 {
            return Err(Error::Policy(format!("unit {:?} is partly public", &a.names[s..e])));
        }
    }

    let mut keep = vec![false; n];
    let mut stack: Vec<usize> = (0..n).filter(|&u| !public[u]).collect();
    for k in KERNEL_NAMES {
        if let Some(i) = a.find_key(&name_key_of_str(k)) {
            stack.push(a.unit_of[i]);
        }
    }
    while let Some(u) = stack.pop() {
        if keep[u] {
            continue;
        }
        keep[u] = true;
        let (deps, missing) = unit_deps(&a, u, !public[u]);
        if missing {
            return Err(Error::Policy(format!("{} refers to a constant missing from the export", a.names[a.units[u].0])));
        }
        stack.extend(deps.into_iter().filter(|&d| !keep[d]));
    }

    let mut stats = PruneStats { input_bytes: full_closure_export.len(), input_decls: a.keys.len(), ..Default::default() };
    let mut witness = PublicWitness { leaf_count: tree.len(), ..Default::default() };
    let mut keep_key: HashMap<Vec<u8>, bool> = HashMap::new();
    for u in (0..n).filter(|&u| keep[u]) {
        let (s, e, _) = a.units[u];
        if public[u] {
            stats.public_units += 1;
            stats.public_decls += e - s;
        } else {
            stats.private_units += 1;
            stats.private_decls += e - s;
        }
        for i in s..e {
            let key = &a.keys[i];
            if public[u] {
                witness.public.push((key.clone(), tree.membership(key).expect("public key is in the tree")));
            } else {
                let p = tree
                    .non_membership(key)
                    .ok_or_else(|| Error::Witness(format!("private declaration {} reuses a public name", a.names[i])))?;
                witness.private.push((key.clone(), p));
            }
            keep_key.insert(key.clone(), public[u]);
        }
    }
    drop(a);

    let (export, stripped) = rewrite(full_closure_export, &keep_key)?;
    stats.public_theorems_stripped = stripped;
    stats.output_bytes = export.len();
    Ok(Pruned { export, witness, stats })
}

// NDJSON names, enough to recompute structured keys of declaration records.
#[derive(Debug, Clone)]
enum NamePart {
    Str(String),
    Num(u64),
}

fn json_name(v: &Value) -> Option<(u64, u64, NamePart)> {
    let id = v.get("in")?.as_u64()?;
    if let Some(s) = v.get("str") {
        Some((id, s.get("pre")?.as_u64()?, NamePart::Str(s.get("str")?.as_str()?.to_string())))
    } else {
        let n = v.get("num")?;
        Some((id, n.get("pre")?.as_u64()?, NamePart::Num(n.get("i")?.as_u64()?)))
    }
}

fn json_comps(names: &HashMap<u64, (u64, NamePart)>, mut id: u64) -> Vec<NamePart> {
    let mut comps = Vec::new();
    while id != 0 {
        match names.get(&id) {
            Some((pre, part)) => {
                comps.push(part.clone());
                id = *pre;
            }
            None => break,
        }
    }
    comps.reverse();
    comps
}

/// Same encoding as `Canon::name_key`.
fn json_key(names: &HashMap<u64, (u64, NamePart)>, id: u64) -> Vec<u8> {
    let mut out = Vec::new();
    for p in json_comps(names, id) {
        match p {
            NamePart::Str(s) => {
                out.push(1);
                out.extend_from_slice(&(s.len() as u32).to_be_bytes());
                out.extend_from_slice(s.as_bytes());
            }
            NamePart::Num(n) => {
                out.push(2);
                out.extend_from_slice(&n.to_be_bytes());
            }
        }
    }
    out
}

const DECL_TAGS: [&str; 6] = ["axiom", "def", "thm", "opaque", "quot", "inductive"];

fn is_decl_line(line: &[u8]) -> bool {
    DECL_TAGS.iter().any(|t| {
        line.len() > t.len() + 3 && line[0] == b'{' && line[1] == b'"' && &line[2..2 + t.len()] == t.as_bytes()
            && line[2 + t.len()] == b'"'
    })
}

fn decl_tag(v: &Value) -> Option<(&'static str, &Value)> {
    DECL_TAGS.iter().find_map(|t| v.get(*t).map(|b| (*t, b)))
}

fn decl_member_name_ids(v: &Value) -> Vec<u64> {
    let Some((tag, b)) = decl_tag(v) else { return vec![] };
    if tag == "inductive" {
        ["types", "ctors", "recs"]
            .iter()
            .flat_map(|f| b.get(*f).and_then(Value::as_array).cloned().unwrap_or_default())
            .filter_map(|x| x.get("name").and_then(Value::as_u64))
            .collect()
    } else {
        b.get("name").and_then(Value::as_u64).into_iter().collect()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tab {
    Name,
    Level,
    Expr,
}

/// Every (table, id) reference a record makes, as JSON-pointer-ish walks.
fn pushr(out: &mut Vec<(Tab, u64)>, t: Tab, x: Option<&Value>) {
    if let Some(i) = x.and_then(Value::as_u64) {
        out.push((t, i));
    }
}

fn refs_of(v: &Value, out: &mut Vec<(Tab, u64)>) {
    let obj = v.as_object().expect("record is an object");
    for (k, b) in obj {
        match k.as_str() {
            "in" | "il" | "ie" | "meta" | "natVal" | "strVal" | "bvar" => {}
            "str" | "num" => pushr(out, Tab::Name, b.get("pre")),
            "succ" => pushr(out, Tab::Level, Some(b)),
            "max" | "imax" => {
                for x in b.as_array().into_iter().flatten() {
                    pushr(out, Tab::Level, Some(x));
                }
            }
            "param" => pushr(out, Tab::Name, Some(b)),
            "sort" => pushr(out, Tab::Level, Some(b)),
            "const" => {
                pushr(out, Tab::Name, b.get("name"));
                for x in b.get("us").and_then(Value::as_array).into_iter().flatten() {
                    pushr(out, Tab::Level, Some(x));
                }
            }
            "app" => {
                pushr(out, Tab::Expr, b.get("fn"));
                pushr(out, Tab::Expr, b.get("arg"));
            }
            "lam" | "forallE" | "letE" => {
                pushr(out, Tab::Name, b.get("name"));
                for f in ["type", "body", "value"] {
                    pushr(out, Tab::Expr, b.get(f));
                }
            }
            "proj" => {
                pushr(out, Tab::Name, b.get("typeName"));
                pushr(out, Tab::Expr, b.get("struct"));
            }
            "inductive" => {
                for f in ["types", "ctors", "recs"] {
                    for x in b.get(f).and_then(Value::as_array).into_iter().flatten() {
                        decl_refs(x, out);
                    }
                }
            }
            "axiom" | "def" | "thm" | "opaque" | "quot" => decl_refs(b, out),
            _ => {}
        }
    }
}

fn decl_refs(b: &Value, out: &mut Vec<(Tab, u64)>) {
    pushr(out, Tab::Name, b.get("name"));
    pushr(out, Tab::Name, b.get("induct"));
    pushr(out, Tab::Expr, b.get("type"));
    pushr(out, Tab::Expr, b.get("value"));
    for f in ["levelParams", "all", "ctors"] {
        for x in b.get(f).and_then(Value::as_array).into_iter().flatten() {
            pushr(out, Tab::Name, Some(x));
        }
    }
    for r in b.get("rules").and_then(Value::as_array).into_iter().flatten() {
        pushr(out, Tab::Name, r.get("ctor"));
        pushr(out, Tab::Expr, r.get("rhs"));
    }
}

fn remap_refs(v: &mut Value, map: &dyn Fn(Tab, u64) -> u64) {
    let set = |x: &mut Value, t: Tab| {
        if let Some(i) = x.as_u64() {
            *x = Value::from(map(t, i));
        }
    };
    let obj = v.as_object_mut().expect("record is an object");
    for (k, b) in obj.iter_mut() {
        match k.as_str() {
            "in" => set(b, Tab::Name),
            "il" => set(b, Tab::Level),
            "ie" => set(b, Tab::Expr),
            "str" | "num" => {
                if let Some(x) = b.get_mut("pre") {
                    set(x, Tab::Name)
                }
            }
            "succ" | "sort" => set(b, Tab::Level),
            "max" | "imax" => b.as_array_mut().into_iter().flatten().for_each(|x| set(x, Tab::Level)),
            "param" => set(b, Tab::Name),
            "const" => {
                if let Some(x) = b.get_mut("name") {
                    set(x, Tab::Name)
                }
                if let Some(us) = b.get_mut("us").and_then(Value::as_array_mut) {
                    us.iter_mut().for_each(|x| set(x, Tab::Level));
                }
            }
            "app" => {
                for f in ["fn", "arg"] {
                    if let Some(x) = b.get_mut(f) {
                        set(x, Tab::Expr)
                    }
                }
            }
            "lam" | "forallE" | "letE" => {
                if let Some(x) = b.get_mut("name") {
                    set(x, Tab::Name)
                }
                for f in ["type", "body", "value"] {
                    if let Some(x) = b.get_mut(f) {
                        set(x, Tab::Expr)
                    }
                }
            }
            "proj" => {
                if let Some(x) = b.get_mut("typeName") {
                    set(x, Tab::Name)
                }
                if let Some(x) = b.get_mut("struct") {
                    set(x, Tab::Expr)
                }
            }
            "inductive" => {
                for f in ["types", "ctors", "recs"] {
                    if let Some(a) = b.get_mut(f).and_then(Value::as_array_mut) {
                        a.iter_mut().for_each(|x| remap_decl(x, map));
                    }
                }
            }
            "axiom" | "def" | "thm" | "opaque" | "quot" => remap_decl(b, map),
            _ => {}
        }
    }
}

fn remap_decl(b: &mut Value, map: &dyn Fn(Tab, u64) -> u64) {
    let set = |x: &mut Value, t: Tab| {
        if let Some(i) = x.as_u64() {
            *x = Value::from(map(t, i));
        }
    };
    for (f, t) in [("name", Tab::Name), ("induct", Tab::Name), ("type", Tab::Expr), ("value", Tab::Expr)] {
        if let Some(x) = b.get_mut(f) {
            set(x, t)
        }
    }
    for f in ["levelParams", "all", "ctors"] {
        if let Some(a) = b.get_mut(f).and_then(Value::as_array_mut) {
            a.iter_mut().for_each(|x| set(x, Tab::Name));
        }
    }
    if let Some(rs) = b.get_mut("rules").and_then(Value::as_array_mut) {
        for r in rs {
            if let Some(x) = r.get_mut("ctor") {
                set(x, Tab::Name)
            }
            if let Some(x) = r.get_mut("rhs") {
                set(x, Tab::Expr)
            }
        }
    }
}

/// Keep the decl lines whose (first) name key is in `keep_key`, everything they reference, and
/// renumber. Public theorems get `value := type`. Returns the export and the stripped count.
fn rewrite(clean: &[u8], keep_key: &HashMap<Vec<u8>, bool>) -> Result<(Vec<u8>, usize), Error> {
    let lines: Vec<&[u8]> = clean.split(|&b| b == b'\n').filter(|l| !l.is_empty()).collect();
    // Pass 1: tables of references, names for keys, kept decl lines.
    let mut names: HashMap<u64, (u64, NamePart)> = HashMap::new();
    let mut refs: [HashMap<u64, Vec<(Tab, u64)>>; 3] = Default::default();
    let mut kept_decls: Vec<(usize, Value)> = Vec::new();
    let mut stripped = 0;
    let tab_ix = |t: Tab| t as usize;
    for (li, line) in lines.iter().enumerate() {
        if li == 0 {
            continue; // meta
        }
        let v: Value = serde_json::from_slice(line).map_err(|e| Error::Parse(e.to_string()))?;
        if is_decl_line(line) {
            let first = decl_member_name_ids(&v).first().copied().unwrap_or(0);
            let key = json_key(&names, first);
            if let Some(&is_public) = keep_key.get(&key) {
                let mut v = v;
                if is_public {
                    if let Some(b) = v.get_mut("thm") {
                        let ty = b.get("type").cloned().unwrap_or(Value::Null);
                        b["value"] = ty;
                        stripped += 1;
                    }
                }
                kept_decls.push((li, v));
            }
            continue;
        }
        let (t, id) = if let Some(i) = v.get("in").and_then(Value::as_u64) {
            if let Some((id, pre, part)) = json_name(&v) {
                names.insert(id, (pre, part));
            }
            (Tab::Name, i)
        } else if let Some(i) = v.get("il").and_then(Value::as_u64) {
            (Tab::Level, i)
        } else if let Some(i) = v.get("ie").and_then(Value::as_u64) {
            (Tab::Expr, i)
        } else {
            return Err(Error::Parse(format!("unknown record on line {}", li + 1)));
        };
        let mut r = Vec::new();
        refs_of(&v, &mut r);
        refs[tab_ix(t)].insert(id, r);
    }
    // Reachability from kept decls.
    let mut live: [HashSet<u64>; 3] = Default::default();
    let mut stack: Vec<(Tab, u64)> = Vec::new();
    for (_, v) in &kept_decls {
        refs_of(v, &mut stack);
    }
    while let Some((t, id)) = stack.pop() {
        if (t != Tab::Expr && id == 0) || !live[tab_ix(t)].insert(id) {
            continue;
        }
        if let Some(r) = refs[tab_ix(t)].get(&id) {
            stack.extend(r.iter().copied());
        }
    }
    // Dense renumbering in original order (names and levels keep 0 = anonymous / zero).
    let mut maps: [HashMap<u64, u64>; 3] = Default::default();
    for t in [Tab::Name, Tab::Level, Tab::Expr] {
        let mut ids: Vec<u64> = live[tab_ix(t)].iter().copied().collect();
        ids.sort_unstable();
        let base = if t == Tab::Expr { 0 } else { 1 };
        let m = &mut maps[tab_ix(t)];
        if t != Tab::Expr {
            m.insert(0, 0);
        }
        for (k, id) in ids.into_iter().enumerate() {
            m.insert(id, k as u64 + base);
        }
    }
    let map = |t: Tab, i: u64| -> u64 { *maps[t as usize].get(&i).expect("reference to a live record") };
    // Pass 2: emit in original order.
    let mut out = Vec::new();
    out.extend_from_slice(lines[0]);
    out.push(b'\n');
    let mut kd = kept_decls.into_iter().peekable();
    for (li, line) in lines.iter().enumerate().skip(1) {
        if kd.peek().is_some_and(|(l, _)| *l == li) {
            let (_, mut v) = kd.next().unwrap();
            remap_refs(&mut v, &map);
            serde_json::to_writer(&mut out, &v).map_err(|e| Error::Encoding(e.to_string()))?;
            out.push(b'\n');
            continue;
        }
        if is_decl_line(line) {
            continue;
        }
        let (t, id) = record_id(line)?;
        if !live[tab_ix(t)].contains(&id) {
            continue;
        }
        let mut v: Value = serde_json::from_slice(line).map_err(|e| Error::Parse(e.to_string()))?;
        remap_refs(&mut v, &map);
        serde_json::to_writer(&mut out, &v).map_err(|e| Error::Encoding(e.to_string()))?;
        out.push(b'\n');
    }
    Ok((out, stripped))
}

/// The table and id of a name/level/expr line, without a full parse.
fn record_id(line: &[u8]) -> Result<(Tab, u64), Error> {
    for (pat, t) in [(&b"\"in\":"[..], Tab::Name), (&b"\"il\":"[..], Tab::Level), (&b"\"ie\":"[..], Tab::Expr)] {
        if let Some(p) = line.windows(pat.len()).position(|w| w == pat) {
            let digits: Vec<u8> = line[p + pat.len()..].iter().copied().take_while(u8::is_ascii_digit).collect();
            let s = std::str::from_utf8(&digits).map_err(|e| Error::Parse(e.to_string()))?;
            return Ok((t, s.parse().map_err(|_| Error::Parse("bad id".into()))?));
        }
    }
    Err(Error::Parse("record without id".into()))
}

