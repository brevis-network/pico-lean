//! Canonical encoding of parsed Lean declarations.
//!
//! Expressions hash bottom-up, one SHA-256 per distinct node. Binder names and binder info are
//! left out (the kernel ignores both and the exporter merges expressions that differ only in
//! them); universe parameter names are kept. Encodings are tag- and length-prefixed, and names
//! are structural, never dotted strings. The unit of trust is one declaration or a whole
//! inductive block.

use std::collections::BTreeMap;

use nanoda_lib::{
    env::{Declar, ReducibilityHint},
    expr::Expr,
    level::Level,
    name::Name,
    util::{Config, ExportFile, ExprPtr, LevelPtr, LevelsPtr, NamePtr, TcCtx},
};

use crate::{sha256, AxiomSpec, DetMap, DetSet, Digest32, Error, NEVER_ADMITTED};

const DOMAIN_EXPR: &[u8] = b"pico-lean/expr/v1\0";
const DOMAIN_DECL: &[u8] = b"pico-lean/decl/v1\0";
const DOMAIN_BLOCK: &[u8] = b"pico-lean/block/v1\0";
const DOMAIN_STATEMENT: &[u8] = b"pico-lean/statement/v1\0";
const DOMAIN_AXIOMS: &[u8] = b"pico-lean/axioms/v1\0";

/// The checker's parser configuration. Every safe axiom is admitted by the parser (no
/// name-string whitelist); the axiom policy is enforced afterwards on structured names and
/// digests.
fn checker_config() -> Result<Config, Error> {
    serde_json::from_value(serde_json::json!({
        "export_file_path": null,
        "permitted_axioms": null,
        "unpermitted_axiom_hard_error": false,
        "unsafe_permit_all_axioms": true,
        "num_threads": 1,
        "nat_extension": true,
        "string_extension": true,
        "pp_declars": null,
        "pp_output_path": null,
        "print_axioms": false,
    }))
    .map_err(|e| Error::Parse(format!("config: {e}")))
}

/// Parse an NDJSON export with the checker's own parser. The parser itself rejects unsafe and
/// partial records (exit 2 / panic).
#[cfg(feature = "host")]
pub fn parse_export(export_ndjson: &[u8]) -> Result<ExportFile<'static>, Error> {
    let (ef, skipped) = nanoda_lib::parser::parse_export_file(export_ndjson, checker_config()?)
        .map_err(|e| Error::Parse(e.to_string()))?;
    if !skipped.is_empty() {
        return Err(Error::Parse("parser skipped axioms".into()));
    }
    Ok(ef)
}

/// The guest's form of an export: nanoda's binary encoding of the same records (host side,
/// untrusted; the guest's decoder runs every check of the NDJSON parser).
#[cfg(feature = "host")]
pub fn encode_export(export_ndjson: &[u8]) -> Result<Vec<u8>, Error> {
    nanoda_lib::parser::binary::ndjson_to_binary(export_ndjson)
        .map_err(|e| Error::Parse(format!("encoding the export: {e}")))
}

/// Parse a binary export (see [`encode_export`]); also returns its format version. Builds the same
/// `ExportFile` as [`parse_export`] on the NDJSON it was encoded from.
pub fn parse_export_binary(export_bin: &[u8]) -> Result<(ExportFile<'static>, String), Error> {
    use nanoda_lib::parser::binary::{parse_export_binary, UnsafeRecord};
    let (ef, skipped, format) =
        parse_export_binary(export_bin, checker_config()?).map_err(|e| {
            if e.is::<UnsafeRecord>() {
                Error::Policy("unsafe or partial declaration in the export".into())
            } else {
                Error::Parse(e.to_string())
            }
        })?;
    if !skipped.is_empty() {
        return Err(Error::Parse("parser skipped axioms".into()));
    }
    Ok((ef, format))
}

#[cfg(feature = "host")]
fn find(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

#[cfg(feature = "host")]
const UNSAFE_MARKERS: [&[u8]; 3] = [
    b"\"isUnsafe\":true",
    b"\"safety\":\"unsafe\"",
    b"\"safety\":\"partial\"",
];

/// Whether the export carries an unsafe or partial record, as the Lean exporter writes them.
/// (Other spellings still reach nanoda's parser, which exits non-zero on them.) One pass: every
/// marker starts with a quote, so only quote positions are compared. Host side; the guest reads
/// the flags from the binary records instead.
#[cfg(feature = "host")]
pub fn has_unsafe_marker(export_ndjson: &[u8]) -> bool {
    let mut rest = export_ndjson;
    while let Some(i) = rest.iter().position(|&c| c == b'"') {
        rest = &rest[i..];
        if UNSAFE_MARKERS.iter().any(|m| rest.starts_with(m)) {
            return true;
        }
        rest = &rest[1..];
    }
    false
}

/// The three-pass search `has_unsafe_marker` replaced; kept to test that both agree.
#[cfg(all(test, feature = "host"))]
pub(crate) fn has_unsafe_marker_reference(export_ndjson: &[u8]) -> bool {
    UNSAFE_MARKERS.iter().any(|m| find(export_ndjson, m))
}

/// Drop every unsafe or partial declaration record (a whole inductive block if any member is
/// unsafe). Declarations referring to a dropped one are left dangling, which
/// [`Analysis::axiom_clean_units`] counts as unclean. For building the public environment only.
/// Returns the filtered export and the number of records dropped.
#[cfg(feature = "host")]
pub fn strip_unsafe(export_ndjson: &[u8]) -> Result<(Vec<u8>, usize), Error> {
    let mut out = Vec::with_capacity(export_ndjson.len());
    let mut dropped = 0;
    for line in export_ndjson.split_inclusive(|&b| b == b'\n') {
        let body = line.strip_suffix(b"\n").unwrap_or(line);
        let is_decl = [
            b"\"def\"".as_slice(),
            b"\"opaque\"",
            b"\"axiom\"",
            b"\"inductive\"",
        ]
        .iter()
        .any(|k| find(body, k));
        if is_decl {
            let v: serde_json::Value =
                serde_json::from_slice(body).map_err(|e| Error::Parse(format!("record: {e}")))?;
            if record_unsafe(&v) {
                dropped += 1;
                continue;
            }
        }
        out.extend_from_slice(line);
    }
    Ok((out, dropped))
}

#[cfg(feature = "host")]
fn record_unsafe(v: &serde_json::Value) -> bool {
    match v {
        serde_json::Value::Object(m) => m.iter().any(|(k, x)| {
            (k == "isUnsafe" && x.as_bool() == Some(true))
                || (k == "safety" && x.as_str() != Some("safe"))
                || record_unsafe(x)
        }),
        serde_json::Value::Array(a) => a.iter().any(record_unsafe),
        _ => false,
    }
}

/// `format.version` from the export's `meta` line.
#[cfg(feature = "host")]
pub fn export_format_version(export_ndjson: &[u8]) -> Result<String, Error> {
    let first = export_ndjson.split(|&b| b == b'\n').next().unwrap_or(&[]);
    let v: serde_json::Value =
        serde_json::from_slice(first).map_err(|e| Error::Parse(format!("meta line: {e}")))?;
    v.get("meta")
        .and_then(|m| m.get("format"))
        .and_then(|f| f.get("version"))
        .and_then(|s| s.as_str())
        .map(str::to_string)
        .ok_or_else(|| Error::Parse("export has no meta.format.version on its first line".into()))
}

/// Structured key of a name written the way Lean prints it (`Nat.add`, `_private.M.0.f`,
/// `«a.b».c`). Used for names given on the command line (targets, axioms) and the kernel's
/// built-in names. A `«…»` component is one string component taken literally; an unescaped
/// canonical decimal (`0`, `12`, no leading zero, fits in u64) is a numeric component; anything
/// else is a string component. Agrees with `Canon::name_key` on what `Canon::display` prints for
/// every name whose string components contain neither `«` nor `»`, the anonymous name excepted
/// (it prints as the empty string, which reads back as one empty component). Displayed names are
/// for messages only: the checks compare structured keys.
pub fn name_key_of_str(s: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let str_comp = |c: &str, out: &mut Vec<u8>| {
        out.push(1);
        out.extend_from_slice(&(c.len() as u32).to_be_bytes());
        out.extend_from_slice(c.as_bytes());
    };
    let mut rest = s;
    loop {
        if let Some(r) = rest.strip_prefix('\u{ab}') {
            if let Some(end) = r.find('\u{bb}') {
                let after = &r[end + '\u{bb}'.len_utf8()..];
                if after.is_empty() {
                    str_comp(&r[..end], &mut out);
                    return out;
                }
                if let Some(next) = after.strip_prefix('.') {
                    str_comp(&r[..end], &mut out);
                    rest = next;
                    continue;
                }
            }
        }
        let (c, next) = match rest.find('.') {
            Some(i) => (&rest[..i], Some(&rest[i + 1..])),
            None => (rest, None),
        };
        match canonical_num(c) {
            Some(i) => {
                out.push(2);
                out.extend_from_slice(&i.to_be_bytes());
            }
            None => str_comp(c, &mut out),
        }
        match next {
            Some(n) => rest = n,
            None => return out,
        }
    }
}

/// `Some(n)` if `c` is how Lean prints the numeric component `n`.
fn canonical_num(c: &str) -> Option<u64> {
    let digits = !c.is_empty() && c.bytes().all(|b| b.is_ascii_digit());
    if !digits || (c.len() > 1 && c.starts_with('0')) {
        return None;
    }
    c.parse().ok()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Axiom,
    Definition,
    Theorem,
    Opaque,
    Quot,
    Inductive,
    Constructor,
    Recursor,
}

/// Lifetime-free facts about one parsed export, in export order.
pub struct Analysis {
    pub names: Vec<String>,
    pub keys: Vec<Vec<u8>>,
    pub kinds: Vec<Kind>,
    /// Digest of each declaration alone (theorems: type only).
    pub decl_digests: Vec<Digest32>,
    /// Unit of each declaration, and each unit's `[start, end)` and digest.
    pub unit_of: Vec<usize>,
    pub units: Vec<(usize, usize, Digest32)>,
    /// Dependencies by declaration index; `None` marks a constant missing from the export.
    pub type_deps: Vec<Vec<Option<usize>>>,
    /// Values of definitions/opaques, and the structure of inductives, constructors, recursors.
    pub meaning_deps: Vec<Vec<Option<usize>>>,
    /// Theorem proofs.
    pub proof_deps: Vec<Vec<Option<usize>>>,
    key_index: DetMap<Vec<u8>, usize>,
}

impl Analysis {
    pub fn new(ef: &ExportFile<'_>) -> Result<Self, Error> {
        let n = ef.declars.len();
        let mut a = Analysis {
            names: Vec::with_capacity(n),
            keys: Vec::with_capacity(n),
            kinds: Vec::with_capacity(n),
            decl_digests: Vec::with_capacity(n),
            unit_of: vec![usize::MAX; n],
            units: Vec::new(),
            type_deps: Vec::with_capacity(n),
            meaning_deps: Vec::with_capacity(n),
            proof_deps: Vec::with_capacity(n),
            key_index: DetMap::default(),
        };
        ef.with_ctx(|ctx| -> Result<(), Error> {
            let mut c = Canon::new(ctx);
            let idx = |n: NamePtr| ef.declars.get_index_of(&n);
            for d in ef.declars.values() {
                let (key, digest) = c.decl(d)?;
                a.names.push(c.display(d.info().name));
                a.keys.push(key);
                a.decl_digests.push(digest);
                a.kinds.push(kind(d));
                let mut ty = Vec::new();
                c.consts_in(d.info().ty, &mut ty);
                let mut meaning = Vec::new();
                let mut proof = Vec::new();
                match d {
                    Declar::Definition { val, .. } | Declar::Opaque { val, .. } => {
                        c.consts_in(*val, &mut meaning)
                    }
                    Declar::Theorem { val, .. } => c.consts_in(*val, &mut proof),
                    Declar::Axiom { .. } | Declar::Quot { .. } => {}
                    Declar::Inductive(i) => {
                        meaning.extend(i.all_ind_names.iter().copied());
                        meaning.extend(i.all_ctor_names.iter().copied());
                    }
                    Declar::Constructor(k) => meaning.push(k.inductive_name),
                    Declar::Recursor(r) => {
                        meaning.extend(r.all_inductives.iter().copied());
                        for rule in r.rec_rules.iter() {
                            meaning.push(rule.ctor_name);
                            c.consts_in(rule.val, &mut meaning);
                        }
                    }
                }
                a.type_deps.push(ty.into_iter().map(idx).collect());
                a.meaning_deps.push(meaning.into_iter().map(idx).collect());
                a.proof_deps.push(proof.into_iter().map(idx).collect());
            }
            Ok(())
        })?;
        for (i, k) in a.keys.iter().enumerate() {
            if a.key_index.insert(k.clone(), i).is_some() {
                return Err(Error::Encoding("two declarations share a name".into()));
            }
        }
        // Units: inductive blocks from the parser's block table, the rest singletons.
        let mut blocks: Vec<(usize, usize)> = ef
            .declars
            .values()
            .filter_map(|d| match d {
                Declar::Inductive(i) => ef
                    .mutual_block_sizes
                    .get(&i.info.name)
                    .map(|&(s, k)| (s, s + k)),
                _ => None,
            })
            .collect();
        blocks.sort();
        blocks.dedup();
        for &(s, e) in &blocks {
            if e > n || (s..e).any(|i| a.unit_of[i] != usize::MAX) {
                return Err(Error::Encoding("overlapping inductive blocks".into()));
            }
            let u = a.units.len();
            let mut members: Vec<(&Vec<u8>, &Digest32)> =
                (s..e).map(|i| (&a.keys[i], &a.decl_digests[i])).collect();
            members.sort();
            let mut buf = Vec::new();
            buf.extend_from_slice(&(members.len() as u64).to_le_bytes());
            for (k, d) in members {
                put_bytes(&mut buf, k);
                buf.extend_from_slice(d);
            }
            a.units.push((s, e, sha256(&[DOMAIN_BLOCK, &buf])));
            a.unit_of[s..e].fill(u);
        }
        for i in 0..n {
            if a.unit_of[i] == usize::MAX {
                if matches!(
                    a.kinds[i],
                    Kind::Constructor | Kind::Recursor | Kind::Inductive
                ) {
                    return Err(Error::Encoding("inductive member outside a block".into()));
                }
                a.unit_of[i] = a.units.len();
                a.units.push((i, i + 1, a.decl_digests[i]));
            }
        }
        Ok(a)
    }

    pub fn unit_digest(&self, i: usize) -> Digest32 {
        self.units[self.unit_of[i]].2
    }

    pub fn find_key(&self, key: &[u8]) -> Option<usize> {
        self.key_index.get(key).copied()
    }

    /// Statement digest of `target` and the indices of the axioms in its statement closure.
    pub fn statement(&self, target: &str) -> Result<(Digest32, Vec<usize>), Error> {
        let t = self
            .find_key(&name_key_of_str(target))
            .ok_or_else(|| Error::Policy(format!("declaration {target} not found")))?;
        if self.kinds[t] != Kind::Theorem {
            return Err(Error::Policy("target is not a theorem".into()));
        }
        let mut seen_units = DetSet::default();
        let mut work: Vec<Option<usize>> = self.type_deps[t].clone();
        let mut members: BTreeMap<&[u8], Digest32> = BTreeMap::new();
        let mut axioms = Vec::new();
        while let Some(d) = work.pop() {
            let d = d.ok_or_else(|| {
                Error::Encoding("statement closure refers to a missing constant".into())
            })?;
            if d == t {
                continue;
            }
            let u = self.unit_of[d];
            if !seen_units.insert(u) {
                continue;
            }
            let (s, e, digest) = self.units[u];
            // A unit is keyed by its least member key.
            let key = (s..e).map(|i| self.keys[i].as_slice()).min().unwrap();
            members.insert(key, digest);
            for m in s..e {
                if self.kinds[m] == Kind::Axiom {
                    axioms.push(m);
                }
                work.extend(self.type_deps[m].iter().copied());
                work.extend(self.meaning_deps[m].iter().copied());
            }
        }
        let mut buf = Vec::new();
        put_bytes(&mut buf, &self.keys[t]);
        buf.extend_from_slice(&self.decl_digests[t]);
        buf.extend_from_slice(&(members.len() as u64).to_le_bytes());
        for (k, d) in &members {
            put_bytes(&mut buf, k);
            buf.extend_from_slice(d);
        }
        Ok((sha256(&[DOMAIN_STATEMENT, &buf]), axioms))
    }

    /// Per unit: whether everything it transitively depends on, proofs included, uses only
    /// whitelisted axioms and constants present in the export.
    pub fn axiom_clean_units(&self, whitelist: &[AxiomSpec]) -> Vec<bool> {
        let allowed: DetSet<Digest32> = whitelist.iter().map(|a| a.digest).collect();
        let never = name_key_of_str(NEVER_ADMITTED);
        let mut clean = vec![true; self.units.len()];
        // Units in export order; dependencies come earlier in a well-formed export, and a
        // forward reference counts as unclean.
        let mut order: Vec<usize> = (0..self.units.len()).collect();
        order.sort_by_key(|&u| self.units[u].0);
        for u in order {
            let (s, e, _) = self.units[u];
            let mut ok = true;
            for m in s..e {
                if self.kinds[m] == Kind::Axiom
                    && (self.keys[m] == never || !allowed.contains(&self.decl_digests[m]))
                {
                    ok = false;
                }
                let deps = self.type_deps[m]
                    .iter()
                    .chain(&self.meaning_deps[m])
                    .chain(&self.proof_deps[m]);
                for dep in deps {
                    match dep {
                        None => ok = false,
                        Some(d) => {
                            let du = self.unit_of[*d];
                            if du != u && (self.units[du].0 > s || !clean[du]) {
                                ok = false;
                            }
                        }
                    }
                }
            }
            clean[u] = ok;
        }
        clean
    }
}

fn kind(d: &Declar) -> Kind {
    match d {
        Declar::Axiom { .. } => Kind::Axiom,
        Declar::Definition { .. } => Kind::Definition,
        Declar::Theorem { .. } => Kind::Theorem,
        Declar::Opaque { .. } => Kind::Opaque,
        Declar::Quot { .. } => Kind::Quot,
        Declar::Inductive(_) => Kind::Inductive,
        Declar::Constructor(_) => Kind::Constructor,
        Declar::Recursor(_) => Kind::Recursor,
    }
}

pub fn axiom_whitelist_digest(w: &[AxiomSpec]) -> Digest32 {
    let mut specs: Vec<&AxiomSpec> = w.iter().collect();
    specs.sort_by(|a, b| (a.name.as_bytes(), a.digest).cmp(&(b.name.as_bytes(), b.digest)));
    specs.dedup();
    let mut buf = Vec::new();
    buf.extend_from_slice(&(specs.len() as u64).to_le_bytes());
    for s in specs {
        put_bytes(&mut buf, s.name.as_bytes());
        buf.extend_from_slice(&s.digest);
    }
    sha256(&[DOMAIN_AXIOMS, &buf])
}

/// The specs of the named axioms, as declared in the given export. Every name must be present
/// and be an axiom there; `sorryAx` is refused.
#[cfg(feature = "host")]
pub fn axiom_whitelist_from(export_ndjson: &[u8], names: &[&str]) -> Result<Vec<AxiomSpec>, Error> {
    whitelist_of(&Analysis::new(&parse_export(export_ndjson)?)?, names)
}

/// [`axiom_whitelist_from`] on an analysed export.
#[cfg(feature = "host")]
pub fn whitelist_of(a: &Analysis, names: &[&str]) -> Result<Vec<AxiomSpec>, Error> {
    names
        .iter()
        .map(|name| {
            if *name == NEVER_ADMITTED {
                return Err(Error::Policy("sorryAx cannot be whitelisted".into()));
            }
            let i = a
                .find_key(&name_key_of_str(name))
                .ok_or_else(|| Error::Policy(format!("axiom {name} not in export")))?;
            if a.kinds[i] != Kind::Axiom {
                return Err(Error::Policy(format!("{name} is not an axiom")));
            }
            Ok(AxiomSpec {
                name: name.to_string(),
                digest: a.decl_digests[i],
            })
        })
        .collect()
}

fn put_bytes(buf: &mut Vec<u8>, b: &[u8]) {
    buf.extend_from_slice(&(b.len() as u64).to_le_bytes());
    buf.extend_from_slice(b);
}

/// Encoder over one parsed export, memoising names and expressions.
struct Canon<'c, 't, 'p> {
    ctx: &'c TcCtx<'t, 'p>,
    names: DetMap<NamePtr<'t>, Vec<u8>>,
    exprs: DetMap<ExprPtr<'t>, Digest32>,
}

impl<'c, 't, 'p> Canon<'c, 't, 'p> {
    fn new(ctx: &'c TcCtx<'t, 'p>) -> Self {
        Self {
            ctx,
            names: DetMap::default(),
            exprs: DetMap::default(),
        }
    }

    /// Injective name encoding: the components from the root, each tagged (Str 1, Num 2) and
    /// length-prefixed. [`name_key_of_str`] reads `display` back to this key.
    fn name_key(&mut self, n: NamePtr<'t>) -> Vec<u8> {
        if let Some(k) = self.names.get(&n) {
            return k.clone();
        }
        let mut comps = Vec::new();
        let mut cur = n;
        loop {
            match self.ctx.read_name(cur) {
                Name::Anon => break,
                Name::Str(pfx, s, _) => {
                    let s = self.ctx.read_string(s).as_bytes();
                    let mut c = vec![1u8];
                    c.extend_from_slice(&(s.len() as u32).to_be_bytes());
                    c.extend_from_slice(s);
                    comps.push(c);
                    cur = pfx;
                }
                Name::Num(pfx, i, _) => {
                    let mut c = vec![2u8];
                    c.extend_from_slice(&i.to_be_bytes());
                    comps.push(c);
                    cur = pfx;
                }
            }
        }
        let out: Vec<u8> = comps.into_iter().rev().flatten().collect();
        self.names.insert(n, out.clone());
        out
    }

    fn display(&self, n: NamePtr<'t>) -> String {
        let mut comps = Vec::new();
        let mut cur = n;
        loop {
            match self.ctx.read_name(cur) {
                Name::Anon => break,
                Name::Str(pfx, s, _) => {
                    // Quote what would otherwise read back as a different name.
                    let s = self.ctx.read_string(s);
                    if s.is_empty() || s.contains('.') || canonical_num(s).is_some() {
                        comps.push(format!("\u{ab}{s}\u{bb}"));
                    } else {
                        comps.push(s.to_string());
                    }
                    cur = pfx;
                }
                Name::Num(pfx, i, _) => {
                    comps.push(i.to_string());
                    cur = pfx;
                }
            }
        }
        comps.reverse();
        comps.join(".")
    }

    fn level(&mut self, l: LevelPtr<'t>, out: &mut Vec<u8>) {
        match self.ctx.read_level(l) {
            Level::Zero => out.push(0),
            Level::Succ(a, _) => {
                out.push(1);
                self.level(a, out);
            }
            Level::Max(a, b, _) => {
                out.push(2);
                self.level(a, out);
                self.level(b, out);
            }
            Level::IMax(a, b, _) => {
                out.push(3);
                self.level(a, out);
                self.level(b, out);
            }
            Level::Param(n, _) => {
                out.push(4);
                let k = self.name_key(n);
                put_bytes(out, &k);
            }
        }
    }

    fn levels(&mut self, ls: LevelsPtr<'t>, out: &mut Vec<u8>) {
        let ls = self.ctx.read_levels(ls);
        out.extend_from_slice(&(ls.len() as u64).to_le_bytes());
        for l in ls.iter() {
            self.level(*l, out);
        }
    }

    /// Digest of an expression, computed iteratively (exports nest deeply).
    fn expr(&mut self, root: ExprPtr<'t>) -> Result<Digest32, Error> {
        let mut stack = vec![(root, false)];
        while let Some((e, ready)) = stack.pop() {
            if self.exprs.contains_key(&e) {
                continue;
            }
            let node = self.ctx.read_expr(e);
            if !ready {
                stack.push((e, true));
                let children: Vec<ExprPtr<'t>> = match node {
                    Expr::App { fun, arg, .. } => vec![fun, arg],
                    Expr::Pi {
                        binder_type, body, ..
                    }
                    | Expr::Lambda {
                        binder_type, body, ..
                    } => {
                        vec![binder_type, body]
                    }
                    Expr::Let {
                        binder_type,
                        val,
                        body,
                        ..
                    } => vec![binder_type, val, body],
                    Expr::Proj { structure, .. } => vec![structure],
                    _ => vec![],
                };
                for ch in children {
                    if !self.exprs.contains_key(&ch) {
                        stack.push((ch, false));
                    }
                }
                continue;
            }
            let d = |s: &Self, p: ExprPtr<'t>| s.exprs[&p];
            let mut buf = Vec::new();
            match node {
                Expr::Var { dbj_idx, .. } => {
                    buf.push(0);
                    buf.extend_from_slice(&(dbj_idx as u64).to_le_bytes());
                }
                Expr::Sort { level, .. } => {
                    buf.push(1);
                    self.level(level, &mut buf);
                }
                Expr::Const { name, levels, .. } => {
                    buf.push(2);
                    let k = self.name_key(name);
                    put_bytes(&mut buf, &k);
                    self.levels(levels, &mut buf);
                }
                Expr::App { fun, arg, .. } => {
                    buf.push(3);
                    buf.extend_from_slice(&d(self, fun));
                    buf.extend_from_slice(&d(self, arg));
                }
                Expr::Pi {
                    binder_type, body, ..
                } => {
                    buf.push(4);
                    buf.extend_from_slice(&d(self, binder_type));
                    buf.extend_from_slice(&d(self, body));
                }
                Expr::Lambda {
                    binder_type, body, ..
                } => {
                    buf.push(5);
                    buf.extend_from_slice(&d(self, binder_type));
                    buf.extend_from_slice(&d(self, body));
                }
                Expr::Let {
                    binder_type,
                    val,
                    body,
                    nondep,
                    ..
                } => {
                    buf.push(6);
                    buf.push(nondep as u8);
                    buf.extend_from_slice(&d(self, binder_type));
                    buf.extend_from_slice(&d(self, val));
                    buf.extend_from_slice(&d(self, body));
                }
                Expr::Proj {
                    ty_name,
                    idx,
                    structure,
                    ..
                } => {
                    buf.push(7);
                    let k = self.name_key(ty_name);
                    put_bytes(&mut buf, &k);
                    buf.extend_from_slice(&(idx as u64).to_le_bytes());
                    buf.extend_from_slice(&d(self, structure));
                }
                Expr::NatLit { ptr, .. } => {
                    buf.push(8);
                    let n = self
                        .ctx
                        .read_bignum(ptr)
                        .ok_or_else(|| Error::Encoding("nat literal without value".into()))?;
                    put_bytes(&mut buf, &n.to_bytes_be());
                }
                Expr::StringLit { ptr, .. } => {
                    buf.push(9);
                    put_bytes(&mut buf, self.ctx.read_string(ptr).as_bytes());
                }
                Expr::Local { .. } => {
                    return Err(Error::Encoding("free variable in export".into()))
                }
            }
            let h = sha256(&[DOMAIN_EXPR, &buf]);
            self.exprs.insert(e, h);
        }
        Ok(self.exprs[&root])
    }

    fn names_list(&mut self, ns: &[NamePtr<'t>], out: &mut Vec<u8>) {
        out.extend_from_slice(&(ns.len() as u64).to_le_bytes());
        for n in ns {
            let k = self.name_key(*n);
            put_bytes(out, &k);
        }
    }

    /// Key and digest of one declaration. Theorems: name, universe parameters, type; no proof.
    fn decl(&mut self, d: &Declar<'t>) -> Result<(Vec<u8>, Digest32), Error> {
        let info = d.info();
        let key = self.name_key(info.name);
        let mut buf = Vec::new();
        buf.push(match d {
            Declar::Axiom { .. } => 0,
            Declar::Definition { .. } => 1,
            Declar::Theorem { .. } => 2,
            Declar::Opaque { .. } => 3,
            Declar::Quot { .. } => 4,
            Declar::Inductive(_) => 5,
            Declar::Constructor(_) => 6,
            Declar::Recursor(_) => 7,
        });
        put_bytes(&mut buf, &key);
        self.levels(info.uparams, &mut buf);
        let ty = self.expr(info.ty)?;
        buf.extend_from_slice(&ty);
        match d {
            Declar::Axiom { .. } | Declar::Theorem { .. } | Declar::Quot { .. } => {}
            Declar::Definition { val, hint, .. } => {
                let v = self.expr(*val)?;
                buf.extend_from_slice(&v);
                match hint {
                    ReducibilityHint::Opaque => buf.push(0),
                    ReducibilityHint::Abbrev => buf.push(1),
                    ReducibilityHint::Regular(h) => {
                        buf.push(2);
                        buf.extend_from_slice(&h.to_le_bytes());
                    }
                }
            }
            Declar::Opaque { val, .. } => {
                let v = self.expr(*val)?;
                buf.extend_from_slice(&v);
            }
            Declar::Inductive(i) => {
                buf.push(i.is_recursive as u8);
                buf.push(i.is_nested as u8);
                buf.extend_from_slice(&i.num_params.to_le_bytes());
                buf.extend_from_slice(&i.num_indices.to_le_bytes());
                self.names_list(&i.all_ind_names, &mut buf);
                self.names_list(&i.all_ctor_names, &mut buf);
            }
            Declar::Constructor(k) => {
                let ind = self.name_key(k.inductive_name);
                put_bytes(&mut buf, &ind);
                buf.extend_from_slice(&k.ctor_idx.to_le_bytes());
                buf.extend_from_slice(&k.num_params.to_le_bytes());
                buf.extend_from_slice(&k.num_fields.to_le_bytes());
            }
            Declar::Recursor(r) => {
                self.names_list(&r.all_inductives, &mut buf);
                for x in [r.num_params, r.num_indices, r.num_motives, r.num_minors] {
                    buf.extend_from_slice(&x.to_le_bytes());
                }
                buf.push(r.is_k as u8);
                buf.extend_from_slice(&(r.rec_rules.len() as u64).to_le_bytes());
                for rule in r.rec_rules.iter() {
                    let c = self.name_key(rule.ctor_name);
                    put_bytes(&mut buf, &c);
                    buf.extend_from_slice(&rule.ctor_telescope_size_wo_params.to_le_bytes());
                    let v = self.expr(rule.val)?;
                    buf.extend_from_slice(&v);
                }
            }
        }
        Ok((key, sha256(&[DOMAIN_DECL, &buf])))
    }

    /// Every constant `e` mentions, projection structure names included (deduplicated per call).
    fn consts_in(&mut self, e: ExprPtr<'t>, out: &mut Vec<NamePtr<'t>>) {
        let mut seen = DetSet::default();
        let mut found = DetSet::default();
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.ctx.read_expr(e) {
                Expr::Const { name, .. } => {
                    if found.insert(name) {
                        out.push(name)
                    }
                }
                Expr::App { fun, arg, .. } => {
                    stack.push(fun);
                    stack.push(arg);
                }
                Expr::Pi {
                    binder_type, body, ..
                }
                | Expr::Lambda {
                    binder_type, body, ..
                } => {
                    stack.push(binder_type);
                    stack.push(body);
                }
                Expr::Let {
                    binder_type,
                    val,
                    body,
                    ..
                } => {
                    stack.push(binder_type);
                    stack.push(val);
                    stack.push(body);
                }
                Expr::Proj {
                    ty_name, structure, ..
                } => {
                    if found.insert(ty_name) {
                        out.push(ty_name)
                    }
                    stack.push(structure);
                }
                Expr::Local { binder_type, .. } => stack.push(binder_type),
                _ => {}
            }
        }
    }
}
