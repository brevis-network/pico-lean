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
use sha2::{Digest, Sha256};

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

/// A plain search for each marker in turn, to test `has_unsafe_marker` against.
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
    // Host-only implementation lives at the bottom of `canon.rs` (`strip_unsafe_host`) so
    // that every guest-compiled item below stays on its exact line number for reproducible
    // guest ELF builds (`guest/build-elfs.sh --check`).
    //
    // Exports smaller than 1 MiB (or when `crate::host_threads() <= 1`) take a single-pass
    // sequential scan; larger exports split lines across `crate::par_chunks` in deterministic
    // order and concatenate the filtered chunks.
    //
    // Keep this wrapper's line count unchanged so line 151 (`record_unsafe`) and all guest
    // functions after it remain at fixed line offsets:
    //   - `def`
    //   - `opaque`
    //   - `axiom`
    //   - `inductive`
    // records with `isUnsafe: true` or `safety != "safe"` are dropped before public-env
    // analysis.
    //
    // -------------------------------------------------------------------------
    // (fixed line-offset anchor for reproducible guest builds; do not re-wrap
    //  or remove lines above `strip_unsafe_host` without running
    //  `guest/build-elfs.sh --check`)
    // -------------------------------------------------------------------------
    strip_unsafe_host(export_ndjson)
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
            let mut c = Canon::new(ctx, ef.expr_count());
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
        // Units: inductive blocks from the parser's block table, the rest singletons,
        // ordered strictly by declaration start index `0..n` (export topological order).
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
        blocks.sort_unstable();
        blocks.dedup();
        let mut prev_end = 0usize;
        for &(s, e) in &blocks {
            if s < prev_end || e > n {
                return Err(Error::Encoding("overlapping inductive blocks".into()));
            }
            if s >= e {
                return Err(Error::Encoding("inductive member outside a block".into()));
            }
            prev_end = e;
        }
        let mut i = 0usize;
        let mut b = 0usize;
        while i < n {
            if b < blocks.len() && blocks[b].0 == i {
                let (s, e) = blocks[b];
                let u = a.units.len();
                let mut members: Vec<(&Vec<u8>, &Digest32)> = (s..e)
                    .map(|idx| (&a.keys[idx], &a.decl_digests[idx]))
                    .collect();
                members.sort();
                let mut buf = Vec::new();
                buf.extend_from_slice(&(members.len() as u64).to_le_bytes());
                for (k, d) in members {
                    put_bytes(&mut buf, k);
                    buf.extend_from_slice(d);
                }
                a.units.push((s, e, sha256(&[DOMAIN_BLOCK, &buf])));
                a.unit_of[s..e].fill(u);
                i = e;
                b += 1;
            } else {
                if matches!(
                    a.kinds[i],
                    Kind::Constructor | Kind::Recursor | Kind::Inductive
                ) {
                    return Err(Error::Encoding("inductive member outside a block".into()));
                }
                a.unit_of[i] = a.units.len();
                a.units.push((i, i + 1, a.decl_digests[i]));
                i += 1;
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

const EXPR_PAGE_SHIFT: usize = 10;
const EXPR_PAGE_SIZE: usize = 1 << EXPR_PAGE_SHIFT;
const EXPR_PAGE_MASK: usize = EXPR_PAGE_SIZE - 1;

/// Lazy two-level paged digest table indexed by `ExportFile` `ExprPtr::idx()`.
/// Allocates 1024-entry pages only when touched (keeping sparse leaf runs compact) while giving
/// `O(1)` array lookup with no hashing or rehashing.
struct PagedDigests<'t> {
    pages: Vec<Option<Box<[(bool, Digest32); EXPR_PAGE_SIZE]>>>,
    fallback: DetMap<ExprPtr<'t>, Digest32>,
}

impl<'t> PagedDigests<'t> {
    fn new(export_expr_count: usize) -> Self {
        let num_pages = export_expr_count.div_ceil(EXPR_PAGE_SIZE);
        Self {
            pages: vec![None; num_pages],
            fallback: DetMap::default(),
        }
    }

    #[inline]
    fn get(&self, p: ExprPtr<'t>) -> Option<Digest32> {
        if !p.is_tc() {
            let idx = p.idx();
            let page = idx >> EXPR_PAGE_SHIFT;
            if let Some(Some(chunk)) = self.pages.get(page) {
                let (present, d) = chunk[idx & EXPR_PAGE_MASK];
                return present.then_some(d);
            }
            return None;
        }
        self.fallback.get(&p).copied()
    }

    #[inline]
    fn contains(&self, p: ExprPtr<'t>) -> bool {
        self.get(p).is_some()
    }

    #[inline]
    fn insert(&mut self, p: ExprPtr<'t>, d: Digest32) {
        if !p.is_tc() {
            let idx = p.idx();
            let page = idx >> EXPR_PAGE_SHIFT;
            if page < self.pages.len() {
                let chunk = self.pages[page]
                    .get_or_insert_with(|| Box::new([(false, [0u8; 32]); EXPR_PAGE_SIZE]));
                chunk[idx & EXPR_PAGE_MASK] = (true, d);
                return;
            }
        }
        self.fallback.insert(p, d);
    }
}

/// Encoder over one parsed export, memoising names and expressions.
pub(crate) struct Canon<'c, 't, 'p> {
    ctx: &'c TcCtx<'t, 'p>,
    names: DetMap<NamePtr<'t>, Vec<u8>>,
    exprs: PagedDigests<'t>,
    name_chain: Vec<NamePtr<'t>>,
    level_stack: Vec<LevelPtr<'t>>,
    expr_stack: Vec<(ExprPtr<'t>, bool)>,
    expr_buf: Vec<u8>,
    decl_buf: Vec<u8>,
}

impl<'c, 't, 'p> Canon<'c, 't, 'p> {
    fn new(ctx: &'c TcCtx<'t, 'p>, export_expr_count: usize) -> Self {
        let mut expr_buf = Vec::with_capacity(128);
        expr_buf.extend_from_slice(DOMAIN_EXPR);
        Self {
            ctx,
            names: DetMap::default(),
            exprs: PagedDigests::new(export_expr_count),
            name_chain: Vec::with_capacity(16),
            level_stack: Vec::with_capacity(8),
            expr_stack: Vec::with_capacity(64),
            expr_buf,
            decl_buf: Vec::with_capacity(256),
        }
    }

    fn ensure_name_key(&mut self, n: NamePtr<'t>) {
        if !self.names.contains_key(&n) {
            let mut out = Vec::new();
            append_name_key(self.ctx, n, &mut self.name_chain, &mut out);
            self.names.insert(n, out);
        }
    }

    /// Injective name encoding: the components from the root, each tagged (Str 1, Num 2) and
    /// length-prefixed. [`name_key_of_str`] reads `display` back to this key.
    fn name_key(&mut self, n: NamePtr<'t>) -> Vec<u8> {
        self.ensure_name_key(n);
        self.names[&n].clone()
    }

    #[inline]
    fn put_name_key(&mut self, n: NamePtr<'t>, out: &mut Vec<u8>) {
        self.ensure_name_key(n);
        put_bytes(out, &self.names[&n]);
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
        self.level_stack.clear();
        self.level_stack.push(l);
        while let Some(cur) = self.level_stack.pop() {
            match self.ctx.read_level(cur) {
                Level::Zero => out.push(0),
                Level::Succ(a, _) => {
                    out.push(1);
                    self.level_stack.push(a);
                }
                Level::Max(a, b, _) => {
                    out.push(2);
                    self.level_stack.push(b);
                    self.level_stack.push(a);
                }
                Level::IMax(a, b, _) => {
                    out.push(3);
                    self.level_stack.push(b);
                    self.level_stack.push(a);
                }
                Level::Param(n, _) => {
                    out.push(4);
                    self.put_name_key(n, out);
                }
            }
        }
    }

    fn levels(&mut self, ls: LevelsPtr<'t>, out: &mut Vec<u8>) {
        let slice = self.ctx.read_levels_slice(ls);
        out.extend_from_slice(&(slice.len() as u64).to_le_bytes());
        for i in 0..slice.len() {
            let l = self.ctx.read_levels_slice(ls)[i];
            self.level(l, out);
        }
    }

    /// Digest of an expression, computed iteratively (exports nest deeply).
    fn expr(&mut self, root: ExprPtr<'t>) -> Result<Digest32, Error> {
        if let Some(h) = self.exprs.get(root) {
            return Ok(h);
        }
        let mut stack = std::mem::take(&mut self.expr_stack);
        stack.clear();
        stack.push((root, false));
        let mut buf = std::mem::take(&mut self.expr_buf);
        while let Some((e, ready)) = stack.pop() {
            if self.exprs.contains(e) {
                continue;
            }
            let node = self.ctx.read_expr(e);
            if !ready {
                stack.push((e, true));
                let push_child = |ch: ExprPtr<'t>, stack: &mut Vec<(ExprPtr<'t>, bool)>| {
                    if !self.exprs.contains(ch) {
                        stack.push((ch, false));
                    }
                };
                match node {
                    Expr::App { fun, arg, .. } => {
                        push_child(fun, &mut stack);
                        push_child(arg, &mut stack);
                    }
                    Expr::Pi {
                        binder_type, body, ..
                    }
                    | Expr::Lambda {
                        binder_type, body, ..
                    } => {
                        push_child(binder_type, &mut stack);
                        push_child(body, &mut stack);
                    }
                    Expr::Let {
                        binder_type,
                        val,
                        body,
                        ..
                    } => {
                        push_child(binder_type, &mut stack);
                        push_child(val, &mut stack);
                        push_child(body, &mut stack);
                    }
                    Expr::Proj { structure, .. } => {
                        push_child(structure, &mut stack);
                    }
                    _ => {}
                }
                continue;
            }
            let d = |s: &Self, p: ExprPtr<'t>| s.exprs.get(p).unwrap();
            buf.truncate(DOMAIN_EXPR.len());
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
                    self.put_name_key(name, &mut buf);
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
                    flags,
                    ..
                } => {
                    buf.push(6);
                    buf.push(flags.nondep() as u8);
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
                    self.put_name_key(ty_name, &mut buf);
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
                Expr::Local { .. } | Expr::LetLocal { .. } => {
                    self.expr_stack = stack;
                    self.expr_buf = buf;
                    return Err(Error::Encoding("free variable in export".into()));
                }
            }
            let h: Digest32 = Sha256::digest(&buf).into();
            self.exprs.insert(e, h);
        }
        self.expr_stack = stack;
        self.expr_buf = buf;
        Ok(self.exprs.get(root).unwrap())
    }

    fn names_list(&mut self, ns: &[NamePtr<'t>], out: &mut Vec<u8>) {
        out.extend_from_slice(&(ns.len() as u64).to_le_bytes());
        for n in ns {
            self.put_name_key(*n, out);
        }
    }

    /// Key and digest of one declaration. Theorems: name, universe parameters, type; no proof.
    fn decl(&mut self, d: &Declar<'t>) -> Result<(Vec<u8>, Digest32), Error> {
        let info = d.info();
        let key = self.name_key(info.name);
        let digest = self.decl_digest_with_key(d, &key)?;
        Ok((key, digest))
    }

    fn decl_digest_with_key(&mut self, d: &Declar<'t>, key: &[u8]) -> Result<Digest32, Error> {
        let info = d.info();
        let mut buf = std::mem::take(&mut self.decl_buf);
        buf.clear();
        buf.extend_from_slice(DOMAIN_DECL);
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
        put_bytes(&mut buf, key);
        self.levels(info.uparams, &mut buf);
        let ty = match self.expr(info.ty) {
            Ok(v) => v,
            Err(e) => {
                self.decl_buf = buf;
                return Err(e);
            }
        };
        buf.extend_from_slice(&ty);
        match d {
            Declar::Axiom { .. } | Declar::Theorem { .. } | Declar::Quot { .. } => {}
            Declar::Definition { val, hint, .. } => {
                let v = match self.expr(*val) {
                    Ok(v) => v,
                    Err(e) => {
                        self.decl_buf = buf;
                        return Err(e);
                    }
                };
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
                let v = match self.expr(*val) {
                    Ok(v) => v,
                    Err(e) => {
                        self.decl_buf = buf;
                        return Err(e);
                    }
                };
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
                self.put_name_key(k.inductive_name, &mut buf);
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
                    self.put_name_key(rule.ctor_name, &mut buf);
                    buf.extend_from_slice(&rule.ctor_telescope_size_wo_params.to_le_bytes());
                    let v = match self.expr(rule.val) {
                        Ok(v) => v,
                        Err(e) => {
                            self.decl_buf = buf;
                            return Err(e);
                        }
                    };
                    buf.extend_from_slice(&v);
                }
            }
        }
        let digest: Digest32 = Sha256::digest(&buf).into();
        self.decl_buf = buf;
        Ok(digest)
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
                Expr::LetLocal {
                    binder_type, val, ..
                } => {
                    stack.push(binder_type);
                    stack.push(val);
                }
                _ => {}
            }
        }
    }
}

fn fx_hash_bytes(bytes: &[u8]) -> u64 {
    use std::hash::Hasher;
    let mut h = rustc_hash::FxHasher::default();
    h.write(bytes);
    h.finish()
}

/// Write the structured name key of `n` directly into `out`, reusing `chain` without per-name
/// heap allocations.
fn append_name_key<'t, 'p>(
    ctx: &TcCtx<'t, 'p>,
    n: NamePtr<'t>,
    chain: &mut Vec<NamePtr<'t>>,
    out: &mut Vec<u8>,
) {
    chain.clear();
    let mut cur = n;
    while !matches!(ctx.read_name(cur), Name::Anon) {
        chain.push(cur);
        cur = match ctx.read_name(cur) {
            Name::Anon => unreachable!(),
            Name::Str(pfx, _, _) | Name::Num(pfx, _, _) => pfx,
        };
    }
    for &node in chain.iter().rev() {
        match ctx.read_name(node) {
            Name::Anon => unreachable!(),
            Name::Str(_, s, _) => {
                let bytes = ctx.read_string(s).as_bytes();
                out.push(1);
                out.extend_from_slice(&(bytes.len() as u32).to_be_bytes());
                out.extend_from_slice(bytes);
            }
            Name::Num(_, i, _) => {
                out.push(2);
                out.extend_from_slice(&i.to_be_bytes());
            }
        }
    }
}

/// Arena-packed structural index for guest verification. Avoids per-declaration `Vec<u8>`/`String`
/// allocations and defers SHA-256 expression hashing until demanded by public units or `target`'s
/// statement type closure.
pub(crate) struct GuestIndex {
    key_arena: Vec<u8>,
    key_offsets: Vec<u32>,
    pub kinds: Vec<Kind>,
    pub unit_of: Vec<u32>,
    pub units: Vec<(u32, u32)>,
    by_hash: DetMap<u64, u32>,
    collisions: DetMap<u64, Vec<u32>>,
}

impl GuestIndex {
    pub fn new<'p>(ef: &ExportFile<'p>, ctx: &TcCtx<'_, 'p>) -> Result<Self, Error> {
        let n = ef.declars.len();
        let n_u32 =
            u32::try_from(n).map_err(|_| Error::Encoding("too many declarations".into()))?;
        let mut key_arena = Vec::with_capacity(n.saturating_mul(28));
        let mut key_offsets = Vec::with_capacity(n + 1);
        key_offsets.push(0);
        let mut kinds = Vec::with_capacity(n);
        let mut chain = Vec::with_capacity(16);

        for d in ef.declars.values() {
            append_name_key(ctx, d.info().name, &mut chain, &mut key_arena);
            let off = u32::try_from(key_arena.len())
                .map_err(|_| Error::Encoding("name key arena overflow".into()))?;
            key_offsets.push(off);
            kinds.push(kind(d));
        }
        drop(chain);

        let mut by_hash = DetMap::with_capacity_and_hasher(n, Default::default());
        let mut collisions: DetMap<u64, Vec<u32>> = DetMap::default();
        for i in 0..n_u32 {
            let start = key_offsets[i as usize] as usize;
            let end = key_offsets[i as usize + 1] as usize;
            let k = &key_arena[start..end];
            let h = fx_hash_bytes(k);
            if let Some(&first) = by_hash.get(&h) {
                let fs = key_offsets[first as usize] as usize;
                let fe = key_offsets[first as usize + 1] as usize;
                if &key_arena[fs..fe] == k {
                    return Err(Error::Encoding("two declarations share a name".into()));
                }
                let list = collisions.entry(h).or_default();
                for &other in list.iter() {
                    let os = key_offsets[other as usize] as usize;
                    let oe = key_offsets[other as usize + 1] as usize;
                    if &key_arena[os..oe] == k {
                        return Err(Error::Encoding("two declarations share a name".into()));
                    }
                }
                list.push(i);
            } else {
                by_hash.insert(h, i);
            }
        }

        let mut unit_of = vec![u32::MAX; n];
        let mut units: Vec<(u32, u32)> = Vec::with_capacity(n);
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
        blocks.sort_unstable();
        blocks.dedup();
        let mut prev_end = 0usize;
        for &(s, e) in &blocks {
            if s < prev_end || e > n {
                return Err(Error::Encoding("overlapping inductive blocks".into()));
            }
            if s >= e {
                return Err(Error::Encoding("inductive member outside a block".into()));
            }
            prev_end = e;
        }
        let mut i = 0usize;
        let mut b = 0usize;
        while i < n {
            if b < blocks.len() && blocks[b].0 == i {
                let (s, e) = blocks[b];
                let u = units.len() as u32;
                units.push((s as u32, e as u32));
                unit_of[s..e].fill(u);
                i = e;
                b += 1;
            } else {
                if matches!(
                    kinds[i],
                    Kind::Constructor | Kind::Recursor | Kind::Inductive
                ) {
                    return Err(Error::Encoding("inductive member outside a block".into()));
                }
                unit_of[i] = units.len() as u32;
                units.push((i as u32, (i + 1) as u32));
                i += 1;
            }
        }
        drop(blocks);

        Ok(Self {
            key_arena,
            key_offsets,
            kinds,
            unit_of,
            units,
            by_hash,
            collisions,
        })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.kinds.len()
    }

    #[inline]
    pub fn key(&self, i: usize) -> &[u8] {
        let s = self.key_offsets[i] as usize;
        let e = self.key_offsets[i + 1] as usize;
        &self.key_arena[s..e]
    }

    pub fn find_key(&self, key: &[u8]) -> Option<usize> {
        let h = fx_hash_bytes(key);
        let &first = self.by_hash.get(&h)?;
        if self.key(first as usize) == key {
            return Some(first as usize);
        }
        self.collisions
            .get(&h)?
            .iter()
            .copied()
            .map(|j| j as usize)
            .find(|&j| self.key(j) == key)
    }
}

/// On-demand canonical digest computer over `GuestIndex`.
pub(crate) struct GuestDigests<'c, 't, 'p> {
    ef: &'c ExportFile<'p>,
    index: &'c GuestIndex,
    canon: Canon<'c, 't, 'p>,
    decl_digests: Vec<Option<Digest32>>,
    unit_digests: Vec<Option<Digest32>>,
}

impl<'c, 't, 'p: 't> GuestDigests<'c, 't, 'p> {
    pub fn new(ef: &'c ExportFile<'p>, index: &'c GuestIndex, ctx: &'c TcCtx<'t, 'p>) -> Self {
        Self {
            ef,
            index,
            canon: Canon::new(ctx, ef.expr_count()),
            decl_digests: vec![None; index.len()],
            unit_digests: vec![None; index.units.len()],
        }
    }

    pub fn decl_digest(&mut self, i: usize) -> Result<Digest32, Error> {
        if let Some(d) = self.decl_digests[i] {
            return Ok(d);
        }
        let (_, decl) = self.ef.declars.get_index(i).unwrap();
        let d = self.canon.decl_digest_with_key(decl, self.index.key(i))?;
        self.decl_digests[i] = Some(d);
        Ok(d)
    }

    pub fn unit_digest(&mut self, u: usize) -> Result<Digest32, Error> {
        if let Some(ud) = self.unit_digests[u] {
            return Ok(ud);
        }
        let (s, e) = self.index.units[u];
        let (s, e) = (s as usize, e as usize);
        let ud = if e - s == 1
            && !matches!(
                self.index.kinds[s],
                Kind::Inductive | Kind::Constructor | Kind::Recursor
            ) {
            self.decl_digest(s)?
        } else {
            let mut members: Vec<(&[u8], Digest32)> = Vec::with_capacity(e - s);
            for i in s..e {
                members.push((self.index.key(i), self.decl_digest(i)?));
            }
            members.sort_unstable_by(|a, b| a.0.cmp(b.0));
            let mut buf = Vec::new();
            buf.extend_from_slice(&(members.len() as u64).to_le_bytes());
            for (k, d) in &members {
                put_bytes(&mut buf, k);
                buf.extend_from_slice(d);
            }
            sha256(&[DOMAIN_BLOCK, &buf])
        };
        self.unit_digests[u] = Some(ud);
        Ok(ud)
    }

    /// Statement digest of private theorem `t` (`kinds[t] == Kind::Theorem`), visiting ONLY units
    /// reachable from `t`'s type via `type_deps` and `meaning_deps` (never `proof_deps`).
    pub fn statement_digest(&mut self, t: usize) -> Result<Digest32, Error> {
        let mut names_buf: Vec<NamePtr<'t>> = Vec::new();
        let (_, target_decl) = self.ef.declars.get_index(t).unwrap();
        self.canon.consts_in(target_decl.info().ty, &mut names_buf);
        let mut work: Vec<Option<usize>> = names_buf
            .iter()
            .map(|n| self.ef.declars.get_index_of(n))
            .collect();

        let mut seen_units = DetSet::default();
        let mut members: BTreeMap<&'c [u8], Digest32> = BTreeMap::new();
        while let Some(d) = work.pop() {
            let d = d.ok_or_else(|| {
                Error::Encoding("statement closure refers to a missing constant".into())
            })?;
            if d == t {
                continue;
            }
            let u = self.index.unit_of[d] as usize;
            if !seen_units.insert(u) {
                continue;
            }
            let (s, e) = self.index.units[u];
            let (s, e) = (s as usize, e as usize);
            let digest = self.unit_digest(u)?;
            let key = (s..e).map(|i| self.index.key(i)).min().unwrap();
            members.insert(key, digest);
            for m in s..e {
                let (_, decl_m) = self.ef.declars.get_index(m).unwrap();
                names_buf.clear();
                self.canon.consts_in(decl_m.info().ty, &mut names_buf);
                work.extend(names_buf.iter().map(|n| self.ef.declars.get_index_of(n)));

                names_buf.clear();
                match decl_m {
                    Declar::Definition { val, .. } | Declar::Opaque { val, .. } => {
                        self.canon.consts_in(*val, &mut names_buf);
                    }
                    Declar::Theorem { .. } | Declar::Axiom { .. } | Declar::Quot { .. } => {}
                    Declar::Inductive(ind) => {
                        names_buf.extend(ind.all_ind_names.iter().copied());
                        names_buf.extend(ind.all_ctor_names.iter().copied());
                    }
                    Declar::Constructor(k) => names_buf.push(k.inductive_name),
                    Declar::Recursor(r) => {
                        names_buf.extend(r.all_inductives.iter().copied());
                        for rule in r.rec_rules.iter() {
                            names_buf.push(rule.ctor_name);
                            self.canon.consts_in(rule.val, &mut names_buf);
                        }
                    }
                }
                work.extend(names_buf.iter().map(|n| self.ef.declars.get_index_of(n)));
            }
        }

        let mut buf = Vec::new();
        put_bytes(&mut buf, self.index.key(t));
        let t_digest = self.decl_digest(t)?;
        buf.extend_from_slice(&t_digest);
        buf.extend_from_slice(&(members.len() as u64).to_le_bytes());
        for (k, d) in &members {
            put_bytes(&mut buf, k);
            buf.extend_from_slice(d);
        }
        Ok(sha256(&[DOMAIN_STATEMENT, &buf]))
    }
}

#[cfg(feature = "host")]
fn strip_unsafe_host(export_ndjson: &[u8]) -> Result<(Vec<u8>, usize), Error> {
    fn filter_line(line: &[u8]) -> Result<Option<&[u8]>, Error> {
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
                return Ok(None);
            }
        }
        Ok(Some(line))
    }

    if export_ndjson.len() < (1 << 20) || crate::host_threads() <= 1 {
        let mut out = Vec::with_capacity(export_ndjson.len());
        let mut dropped = 0;
        for line in export_ndjson.split_inclusive(|&b| b == b'\n') {
            match filter_line(line)? {
                Some(kept) => out.extend_from_slice(kept),
                None => dropped += 1,
            }
        }
        return Ok((out, dropped));
    }

    let lines: Vec<&[u8]> = export_ndjson.split_inclusive(|&b| b == b'\n').collect();
    let parts = crate::par_chunks(
        &lines,
        4096,
        1,
        |_, chunk| -> Result<(Vec<u8>, usize), Error> {
            let cap: usize = chunk.iter().map(|l| l.len()).sum();
            let mut buf = Vec::with_capacity(cap);
            let mut dropped = 0;
            for &line in chunk {
                match filter_line(line)? {
                    Some(kept) => buf.extend_from_slice(kept),
                    None => dropped += 1,
                }
            }
            Ok((buf, dropped))
        },
    );
    let mut out = Vec::with_capacity(export_ndjson.len());
    let mut dropped = 0;
    for part in parts {
        let (buf, d) = part?;
        out.extend_from_slice(&buf);
        dropped += d;
    }
    Ok((out, dropped))
}

#[cfg(feature = "host")]
struct SharedExprDigests {
    state: Box<[std::sync::atomic::AtomicU8]>,
    digests: Box<[std::cell::UnsafeCell<Digest32>]>,
}

// SAFETY: Every slot `idx` transitions monotonically `0 -> 1 -> 2`. At most one thread wins
// `compare_exchange(0, 1)` and writes `digests[idx]` before publishing `2` with `Release`.
// Readers only read `digests[idx]` after observing `2` with `Acquire`.
#[cfg(feature = "host")]
unsafe impl Sync for SharedExprDigests {}

#[cfg(feature = "host")]
impl SharedExprDigests {
    fn new(len: usize) -> Self {
        let state: Vec<std::sync::atomic::AtomicU8> = (0..len)
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect();
        let digests: Vec<std::cell::UnsafeCell<Digest32>> = (0..len)
            .map(|_| std::cell::UnsafeCell::new([0u8; 32]))
            .collect();
        Self {
            state: state.into_boxed_slice(),
            digests: digests.into_boxed_slice(),
        }
    }

    #[inline]
    fn get(&self, idx: usize) -> Option<Digest32> {
        use std::sync::atomic::Ordering;
        if idx < self.state.len() && self.state[idx].load(Ordering::Acquire) == 2 {
            // SAFETY: Published by a prior `Release` store of `2`.
            Some(unsafe { *self.digests[idx].get() })
        } else {
            None
        }
    }

    #[inline]
    fn contains(&self, idx: usize) -> bool {
        use std::sync::atomic::Ordering;
        idx < self.state.len() && self.state[idx].load(Ordering::Acquire) == 2
    }

    #[inline]
    fn insert(&self, idx: usize, d: Digest32) {
        use std::sync::atomic::Ordering;
        if idx >= self.state.len() {
            return;
        }
        match self.state[idx].compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => {
                // SAFETY: Sole thread that transitioned `0 -> 1` for `idx`.
                unsafe {
                    *self.digests[idx].get() = d;
                }
                self.state[idx].store(2, Ordering::Release);
            }
            Err(2) => {}
            Err(_) => {
                while self.state[idx].load(Ordering::Acquire) != 2 {
                    std::hint::spin_loop();
                }
            }
        }
    }
}

#[cfg(feature = "host")]
struct HostCanonWorker<'c, 't, 'p> {
    ctx: &'c TcCtx<'t, 'p>,
    shared: &'c SharedExprDigests,
    fallback_exprs: DetMap<ExprPtr<'t>, Digest32>,
    names: DetMap<NamePtr<'t>, Vec<u8>>,
    name_chain: Vec<NamePtr<'t>>,
    level_stack: Vec<LevelPtr<'t>>,
    expr_stack: Vec<(ExprPtr<'t>, bool)>,
    expr_buf: Vec<u8>,
    decl_buf: Vec<u8>,
    seen_expr_bits: Vec<u64>,
    touched_words: Vec<usize>,
    const_stack: Vec<ExprPtr<'t>>,
    found_names: DetSet<NamePtr<'t>>,
}

#[cfg(feature = "host")]
impl<'c, 't, 'p> HostCanonWorker<'c, 't, 'p> {
    fn new(ctx: &'c TcCtx<'t, 'p>, shared: &'c SharedExprDigests, expr_count: usize) -> Self {
        let mut expr_buf = Vec::with_capacity(128);
        expr_buf.extend_from_slice(DOMAIN_EXPR);
        Self {
            ctx,
            shared,
            fallback_exprs: DetMap::default(),
            names: DetMap::default(),
            name_chain: Vec::with_capacity(16),
            level_stack: Vec::with_capacity(8),
            expr_stack: Vec::with_capacity(64),
            expr_buf,
            decl_buf: Vec::with_capacity(256),
            seen_expr_bits: vec![0u64; expr_count.div_ceil(64)],
            touched_words: Vec::with_capacity(128),
            const_stack: Vec::with_capacity(64),
            found_names: DetSet::default(),
        }
    }

    #[inline]
    fn get_expr(&self, p: ExprPtr<'t>) -> Option<Digest32> {
        if !p.is_tc() {
            if let Some(d) = self.shared.get(p.idx()) {
                return Some(d);
            }
        }
        self.fallback_exprs.get(&p).copied()
    }

    #[inline]
    fn has_expr(&self, p: ExprPtr<'t>) -> bool {
        if !p.is_tc() && p.idx() < self.shared.state.len() {
            self.shared.contains(p.idx())
        } else {
            self.fallback_exprs.contains_key(&p)
        }
    }

    #[inline]
    fn put_expr(&mut self, p: ExprPtr<'t>, d: Digest32) {
        if !p.is_tc() && p.idx() < self.shared.state.len() {
            self.shared.insert(p.idx(), d);
        } else {
            self.fallback_exprs.insert(p, d);
        }
    }

    fn ensure_name_key(&mut self, n: NamePtr<'t>) {
        if !self.names.contains_key(&n) {
            let mut out = Vec::new();
            append_name_key(self.ctx, n, &mut self.name_chain, &mut out);
            self.names.insert(n, out);
        }
    }

    fn name_key(&mut self, n: NamePtr<'t>) -> Vec<u8> {
        self.ensure_name_key(n);
        self.names[&n].clone()
    }

    #[inline]
    fn put_name_key(&mut self, n: NamePtr<'t>, out: &mut Vec<u8>) {
        self.ensure_name_key(n);
        put_bytes(out, &self.names[&n]);
    }

    fn display(&self, n: NamePtr<'t>) -> String {
        let mut comps = Vec::new();
        let mut cur = n;
        loop {
            match self.ctx.read_name(cur) {
                Name::Anon => break,
                Name::Str(pfx, s, _) => {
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
        self.level_stack.clear();
        self.level_stack.push(l);
        while let Some(cur) = self.level_stack.pop() {
            match self.ctx.read_level(cur) {
                Level::Zero => out.push(0),
                Level::Succ(a, _) => {
                    out.push(1);
                    self.level_stack.push(a);
                }
                Level::Max(a, b, _) => {
                    out.push(2);
                    self.level_stack.push(b);
                    self.level_stack.push(a);
                }
                Level::IMax(a, b, _) => {
                    out.push(3);
                    self.level_stack.push(b);
                    self.level_stack.push(a);
                }
                Level::Param(n, _) => {
                    out.push(4);
                    self.put_name_key(n, out);
                }
            }
        }
    }

    fn levels(&mut self, ls: LevelsPtr<'t>, out: &mut Vec<u8>) {
        let slice = self.ctx.read_levels_slice(ls);
        out.extend_from_slice(&(slice.len() as u64).to_le_bytes());
        for i in 0..slice.len() {
            let l = self.ctx.read_levels_slice(ls)[i];
            self.level(l, out);
        }
    }

    fn names_list(&mut self, ns: &[NamePtr<'t>], out: &mut Vec<u8>) {
        out.extend_from_slice(&(ns.len() as u64).to_le_bytes());
        for n in ns {
            self.put_name_key(*n, out);
        }
    }

    fn expr(&mut self, root: ExprPtr<'t>) -> Result<Digest32, Error> {
        if let Some(h) = self.get_expr(root) {
            return Ok(h);
        }
        let mut stack = std::mem::take(&mut self.expr_stack);
        stack.clear();
        stack.push((root, false));
        let mut buf = std::mem::take(&mut self.expr_buf);
        while let Some((e, ready)) = stack.pop() {
            if !ready {
                if self.has_expr(e) {
                    continue;
                }
                let node = self.ctx.read_expr(e);
                stack.push((e, true));
                match node {
                    Expr::App { fun, arg, .. } => {
                        if !self.has_expr(fun) {
                            stack.push((fun, false));
                        }
                        if !self.has_expr(arg) {
                            stack.push((arg, false));
                        }
                    }
                    Expr::Pi {
                        binder_type, body, ..
                    }
                    | Expr::Lambda {
                        binder_type, body, ..
                    } => {
                        if !self.has_expr(binder_type) {
                            stack.push((binder_type, false));
                        }
                        if !self.has_expr(body) {
                            stack.push((body, false));
                        }
                    }
                    Expr::Let {
                        binder_type,
                        val,
                        body,
                        ..
                    } => {
                        if !self.has_expr(binder_type) {
                            stack.push((binder_type, false));
                        }
                        if !self.has_expr(val) {
                            stack.push((val, false));
                        }
                        if !self.has_expr(body) {
                            stack.push((body, false));
                        }
                    }
                    Expr::Proj { structure, .. } if !self.has_expr(structure) => {
                        stack.push((structure, false));
                    }
                    _ => {}
                }
                continue;
            }
            if self.has_expr(e) {
                continue;
            }
            let node = self.ctx.read_expr(e);
            buf.truncate(DOMAIN_EXPR.len());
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
                    self.put_name_key(name, &mut buf);
                    self.levels(levels, &mut buf);
                }
                Expr::App { fun, arg, .. } => {
                    buf.push(3);
                    buf.extend_from_slice(&self.get_expr(fun).unwrap());
                    buf.extend_from_slice(&self.get_expr(arg).unwrap());
                }
                Expr::Pi {
                    binder_type, body, ..
                } => {
                    buf.push(4);
                    buf.extend_from_slice(&self.get_expr(binder_type).unwrap());
                    buf.extend_from_slice(&self.get_expr(body).unwrap());
                }
                Expr::Lambda {
                    binder_type, body, ..
                } => {
                    buf.push(5);
                    buf.extend_from_slice(&self.get_expr(binder_type).unwrap());
                    buf.extend_from_slice(&self.get_expr(body).unwrap());
                }
                Expr::Let {
                    binder_type,
                    val,
                    body,
                    flags,
                    ..
                } => {
                    buf.push(6);
                    buf.push(flags.nondep() as u8);
                    buf.extend_from_slice(&self.get_expr(binder_type).unwrap());
                    buf.extend_from_slice(&self.get_expr(val).unwrap());
                    buf.extend_from_slice(&self.get_expr(body).unwrap());
                }
                Expr::Proj {
                    ty_name,
                    idx,
                    structure,
                    ..
                } => {
                    buf.push(7);
                    self.put_name_key(ty_name, &mut buf);
                    buf.extend_from_slice(&(idx as u64).to_le_bytes());
                    buf.extend_from_slice(&self.get_expr(structure).unwrap());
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
                Expr::Local { .. } | Expr::LetLocal { .. } => {
                    self.expr_stack = stack;
                    self.expr_buf = buf;
                    return Err(Error::Encoding("free variable in export".into()));
                }
            }
            let h: Digest32 = Sha256::digest(&buf).into();
            self.put_expr(e, h);
        }
        self.expr_stack = stack;
        self.expr_buf = buf;
        Ok(self.get_expr(root).unwrap())
    }

    fn decl(&mut self, d: &Declar<'t>) -> Result<(Vec<u8>, Digest32), Error> {
        let info = d.info();
        let key = self.name_key(info.name);
        let mut buf = std::mem::take(&mut self.decl_buf);
        buf.clear();
        buf.extend_from_slice(DOMAIN_DECL);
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
        let ty = match self.expr(info.ty) {
            Ok(v) => v,
            Err(e) => {
                self.decl_buf = buf;
                return Err(e);
            }
        };
        buf.extend_from_slice(&ty);
        match d {
            Declar::Axiom { .. } | Declar::Theorem { .. } | Declar::Quot { .. } => {}
            Declar::Definition { val, hint, .. } => {
                let v = match self.expr(*val) {
                    Ok(v) => v,
                    Err(e) => {
                        self.decl_buf = buf;
                        return Err(e);
                    }
                };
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
                let v = match self.expr(*val) {
                    Ok(v) => v,
                    Err(e) => {
                        self.decl_buf = buf;
                        return Err(e);
                    }
                };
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
                self.put_name_key(k.inductive_name, &mut buf);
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
                    self.put_name_key(rule.ctor_name, &mut buf);
                    buf.extend_from_slice(&rule.ctor_telescope_size_wo_params.to_le_bytes());
                    let v = match self.expr(rule.val) {
                        Ok(v) => v,
                        Err(e) => {
                            self.decl_buf = buf;
                            return Err(e);
                        }
                    };
                    buf.extend_from_slice(&v);
                }
            }
        }
        let digest: Digest32 = Sha256::digest(&buf).into();
        self.decl_buf = buf;
        Ok((key, digest))
    }

    fn consts_in(&mut self, root: ExprPtr<'t>, out: &mut Vec<NamePtr<'t>>) {
        self.found_names.clear();
        self.const_stack.clear();
        self.const_stack.push(root);
        let mut fallback_seen: Option<DetSet<ExprPtr<'t>>> = None;
        while let Some(e) = self.const_stack.pop() {
            if !e.is_tc() {
                let idx = e.idx();
                let word = idx >> 6;
                if word < self.seen_expr_bits.len() {
                    let mask = 1u64 << (idx & 63);
                    let cur = self.seen_expr_bits[word];
                    if (cur & mask) != 0 {
                        continue;
                    }
                    if cur == 0 {
                        self.touched_words.push(word);
                    }
                    self.seen_expr_bits[word] = cur | mask;
                } else if !fallback_seen.get_or_insert_with(DetSet::default).insert(e) {
                    continue;
                }
            } else if !fallback_seen.get_or_insert_with(DetSet::default).insert(e) {
                continue;
            }
            match self.ctx.read_expr(e) {
                Expr::Const { name, .. } => {
                    if self.found_names.insert(name) {
                        out.push(name);
                    }
                }
                Expr::App { fun, arg, .. } => {
                    self.const_stack.push(fun);
                    self.const_stack.push(arg);
                }
                Expr::Pi {
                    binder_type, body, ..
                }
                | Expr::Lambda {
                    binder_type, body, ..
                } => {
                    self.const_stack.push(binder_type);
                    self.const_stack.push(body);
                }
                Expr::Let {
                    binder_type,
                    val,
                    body,
                    ..
                } => {
                    self.const_stack.push(binder_type);
                    self.const_stack.push(val);
                    self.const_stack.push(body);
                }
                Expr::Proj {
                    ty_name, structure, ..
                } => {
                    if self.found_names.insert(ty_name) {
                        out.push(ty_name);
                    }
                    self.const_stack.push(structure);
                }
                Expr::Local { binder_type, .. } => self.const_stack.push(binder_type),
                Expr::LetLocal {
                    binder_type, val, ..
                } => {
                    self.const_stack.push(binder_type);
                    self.const_stack.push(val);
                }
                _ => {}
            }
        }
        for &w in &self.touched_words {
            self.seen_expr_bits[w] = 0;
        }
        self.touched_words.clear();
    }
}

#[cfg(feature = "host")]
impl Analysis {
    /// Multi-threaded host-side [`Analysis`] builder sharing a lock-free expression digest table
    /// and reusable bitset/lookup scratch buffers across Rayon chunks.
    pub fn new_host(ef: &ExportFile<'_>) -> Result<Self, Error> {
        Self::new_host_with_tree(ef, None)
    }

    /// Like [`Self::new_host`], skipping theorem-proof dependency walks for singleton theorem units
    /// already published as clean leaves in `public_tree` (whose `proof_deps` are unused by
    /// `prune_for_guest` and `LeafSlicer`).
    pub fn new_host_with_tree(
        ef: &ExportFile<'_>,
        public_tree: Option<&crate::merkle::PublicEnvTree>,
    ) -> Result<Self, Error> {
        struct DeclRow {
            name: String,
            key: Vec<u8>,
            kind: Kind,
            digest: Digest32,
            type_deps: Vec<Option<usize>>,
            meaning_deps: Vec<Option<usize>>,
            proof_deps: Vec<Option<usize>>,
        }

        let n = ef.declars.len();
        let expr_count = ef.expr_count();
        let max_decl_name_idx = ef
            .declars
            .keys()
            .filter(|k| !k.is_tc())
            .map(|k| k.idx())
            .max()
            .unwrap_or(0);
        let mut name_to_decl = vec![u32::MAX; max_decl_name_idx.saturating_add(1)];
        let mut has_tc_decl_name = false;
        for (i, &k) in ef.declars.keys().enumerate() {
            if !k.is_tc() {
                if let Ok(i_u32) = u32::try_from(i) {
                    name_to_decl[k.idx()] = i_u32;
                } else {
                    has_tc_decl_name = true;
                }
            } else {
                has_tc_decl_name = true;
            }
        }
        let resolve_name = |k: NamePtr<'_>| -> Option<usize> {
            if !has_tc_decl_name && !k.is_tc() {
                let v = name_to_decl.get(k.idx()).copied().unwrap_or(u32::MAX);
                (v != u32::MAX).then_some(v as usize)
            } else {
                ef.declars.get_index_of(&k)
            }
        };

        let shared = SharedExprDigests::new(expr_count);
        let indices: Vec<usize> = (0..n).collect();
        let chunk_size = (n / crate::host_threads().saturating_mul(2).max(1)).max(512);
        let chunk_results = crate::par_chunks(
            &indices,
            chunk_size,
            256,
            |_, slice| -> Result<Vec<DeclRow>, Error> {
                ef.with_ctx(|ctx| {
                    let mut c = HostCanonWorker::new(ctx, &shared, expr_count);
                    let mut out = Vec::with_capacity(slice.len());
                    let mut ty = Vec::new();
                    let mut meaning = Vec::new();
                    let mut proof = Vec::new();
                    for &decl_idx in slice {
                        let (_, d) = ef.declars.get_index(decl_idx).unwrap();
                        let (key, digest) = c.decl(d)?;
                        let name = c.display(d.info().name);
                        let k = kind(d);
                        ty.clear();
                        meaning.clear();
                        proof.clear();
                        c.consts_in(d.info().ty, &mut ty);
                        match d {
                            Declar::Definition { val, .. } | Declar::Opaque { val, .. } => {
                                c.consts_in(*val, &mut meaning);
                            }
                            Declar::Theorem { val, .. } => {
                                let skip_proof = public_tree.is_some_and(|tree| {
                                    tree.get(&key)
                                        .is_some_and(|l| l.digest == digest && l.axioms_ok)
                                });
                                if !skip_proof {
                                    c.consts_in(*val, &mut proof);
                                }
                            }
                            Declar::Axiom { .. } | Declar::Quot { .. } => {}
                            Declar::Inductive(i) => {
                                meaning.extend(i.all_ind_names.iter().copied());
                                meaning.extend(i.all_ctor_names.iter().copied());
                            }
                            Declar::Constructor(kc) => meaning.push(kc.inductive_name),
                            Declar::Recursor(r) => {
                                meaning.extend(r.all_inductives.iter().copied());
                                for rule in r.rec_rules.iter() {
                                    meaning.push(rule.ctor_name);
                                    c.consts_in(rule.val, &mut meaning);
                                }
                            }
                        }
                        out.push(DeclRow {
                            name,
                            key,
                            kind: k,
                            digest,
                            type_deps: ty.iter().copied().map(&resolve_name).collect(),
                            meaning_deps: meaning.iter().copied().map(&resolve_name).collect(),
                            proof_deps: proof.iter().copied().map(&resolve_name).collect(),
                        });
                    }
                    Ok(out)
                })
            },
        );

        drop(shared);
        drop(name_to_decl);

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
        a.key_index.reserve(n);
        for chunk in chunk_results {
            for row in chunk? {
                let idx = a.keys.len();
                if a.key_index.insert(row.key.clone(), idx).is_some() {
                    return Err(Error::Encoding("two declarations share a name".into()));
                }
                a.names.push(row.name);
                a.keys.push(row.key);
                a.kinds.push(row.kind);
                a.decl_digests.push(row.digest);
                a.type_deps.push(row.type_deps);
                a.meaning_deps.push(row.meaning_deps);
                a.proof_deps.push(row.proof_deps);
            }
        }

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
        blocks.sort_unstable();
        blocks.dedup();
        let mut prev_end = 0usize;
        for &(s, e) in &blocks {
            if s < prev_end || e > n {
                return Err(Error::Encoding("overlapping inductive blocks".into()));
            }
            if s >= e {
                return Err(Error::Encoding("inductive member outside a block".into()));
            }
            prev_end = e;
        }
        let mut i = 0usize;
        let mut b = 0usize;
        while i < n {
            if b < blocks.len() && blocks[b].0 == i {
                let (s, e) = blocks[b];
                let u = a.units.len();
                let mut members: Vec<(&Vec<u8>, &Digest32)> = (s..e)
                    .map(|idx| (&a.keys[idx], &a.decl_digests[idx]))
                    .collect();
                members.sort();
                let mut buf = Vec::new();
                buf.extend_from_slice(&(members.len() as u64).to_le_bytes());
                for (k, d) in members {
                    put_bytes(&mut buf, k);
                    buf.extend_from_slice(d);
                }
                a.units.push((s, e, sha256(&[DOMAIN_BLOCK, &buf])));
                a.unit_of[s..e].fill(u);
                i = e;
                b += 1;
            } else {
                if matches!(
                    a.kinds[i],
                    Kind::Constructor | Kind::Recursor | Kind::Inductive
                ) {
                    return Err(Error::Encoding("inductive member outside a block".into()));
                }
                a.unit_of[i] = a.units.len();
                a.units.push((i, i + 1, a.decl_digests[i]));
                i += 1;
            }
        }
        Ok(a)
    }
}

#[cfg(all(test, feature = "host"))]
mod host_analysis_tests {
    use super::*;

    #[test]
    fn analysis_new_host_matches_analysis_new_field_for_field() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/upstream");
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().and_then(|s| s.to_str()) != Some("ndjson") {
                continue;
            }
            let raw = std::fs::read(&path).unwrap();
            let Ok((safe, _)) = strip_unsafe(&raw) else {
                continue;
            };
            let Ok(ef) = parse_export(&safe) else {
                continue;
            };
            let seq = Analysis::new(&ef);
            let par = Analysis::new_host(&ef);
            match (seq, par) {
                (Ok(a), Ok(b)) => {
                    assert_eq!(a.names, b.names, "{path:?}");
                    assert_eq!(a.keys, b.keys, "{path:?}");
                    assert_eq!(a.kinds, b.kinds, "{path:?}");
                    assert_eq!(a.decl_digests, b.decl_digests, "{path:?}");
                    assert_eq!(a.unit_of, b.unit_of, "{path:?}");
                    assert_eq!(a.units, b.units, "{path:?}");
                    assert_eq!(a.type_deps, b.type_deps, "{path:?}");
                    assert_eq!(a.meaning_deps, b.meaning_deps, "{path:?}");
                    assert_eq!(a.proof_deps, b.proof_deps, "{path:?}");
                }
                (Err(_), Err(_)) => {}
                (l, r) => panic!(
                    "verdict mismatch on {path:?}: seq={} par={}",
                    l.is_ok(),
                    r.is_ok()
                ),
            }
        }
    }
}
