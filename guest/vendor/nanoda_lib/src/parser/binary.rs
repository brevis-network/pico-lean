//! Compact binary form of a lean4export NDJSON file.
//!
//! One record per NDJSON line, in the same order and with the same back-references, but without
//! keys, decimal numbers or the explicit `in`/`il`/`ie` index: a name, level or expr record's index
//! is the next slot of its table, which is what the JSON `i` field must equal anyway. The decoder
//! rebuilds the `ExportJsonVal` the JSON front end would produce and hands it to the same
//! `Parser::apply`, so every check of the JSON path runs unchanged; the encoder is untrusted.
//!
//! Layout: `NDBX` `01`, then records `tag:u8 fields...`. Integers are minimal LEB128, range
//! checked to their field width; strings and byte strings are `len` + bytes (UTF-8 checked);
//! bools are 0/1; nat literals are little-endian magnitude bytes; vectors are `len` + items.

use super::*;
use num_bigint::BigUint;

const MAGIC: &[u8; 5] = b"NDBX\x01";

/// The error [`parse_export_binary`] returns for an unsafe or partial declaration.
#[derive(Debug)]
pub struct UnsafeRecord;

impl std::fmt::Display for UnsafeRecord {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("binary export: unsafe or partial declaration")
    }
}

impl Error for UnsafeRecord {}

mod tag {
    pub const META: u8 = 0;
    pub const NAME_STR: u8 = 1;
    pub const NAME_NUM: u8 = 2;
    pub const LVL_SUCC: u8 = 3;
    pub const LVL_MAX: u8 = 4;
    pub const LVL_IMAX: u8 = 5;
    pub const LVL_PARAM: u8 = 6;
    pub const NAT_LIT: u8 = 7;
    pub const STR_LIT: u8 = 8;
    pub const MDATA: u8 = 9;
    pub const LET: u8 = 10;
    pub const CONST: u8 = 11;
    pub const APP: u8 = 12;
    pub const PI: u8 = 13;
    pub const LAM: u8 = 14;
    pub const PROJ: u8 = 15;
    pub const SORT: u8 = 16;
    pub const BVAR: u8 = 17;
    pub const AXIOM: u8 = 18;
    pub const THM: u8 = 19;
    pub const DEFN: u8 = 20;
    pub const OPAQUE: u8 = 21;
    pub const QUOT: u8 = 22;
    pub const INDUCTIVE: u8 = 23;
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Table {
    Name,
    Level,
    Expr,
    None,
}

fn table_of(v: &ExportJsonVal<'_>) -> Table {
    use ExportJsonVal::*;
    match v {
        NameStr { .. } | NameNum { .. } => Table::Name,
        LevelSucc(_) | LevelMax(_) | LevelIMax(_) | LevelParam(_) => Table::Level,
        NatLit(_) | StrLit(_) | ExprMData { .. } | ExprLet { .. } | ExprConst { .. } | ExprApp { .. }
        | ExprPi { .. } | ExprLambda { .. } | ExprProj { .. } | ExprSort(_) | ExprBVar(_) => Table::Expr,
        _ => Table::None,
    }
}

// ---------------------------------------------------------------------------------------------
// Encoder (host side, untrusted).

struct W(Vec<u8>);

impl W {
    fn u(&mut self, mut x: u64) {
        loop {
            let b = (x & 0x7f) as u8;
            x >>= 7;
            if x == 0 {
                self.0.push(b);
                return;
            }
            self.0.push(b | 0x80);
        }
    }
    fn b(&mut self, x: bool) { self.0.push(x as u8) }
    fn bytes(&mut self, s: &[u8]) {
        self.u(s.len() as u64);
        self.0.extend_from_slice(s);
    }
    fn s(&mut self, s: &str) { self.bytes(s.as_bytes()) }
    fn v(&mut self, xs: &[u32]) {
        self.u(xs.len() as u64);
        for &x in xs {
            self.u(x as u64)
        }
    }
    fn binder(&mut self, b: BinderStyle) {
        self.0.push(match b {
            BinderStyle::Default => 0,
            BinderStyle::Implicit => 1,
            BinderStyle::StrictImplicit => 2,
            BinderStyle::InstanceImplicit => 3,
        })
    }
}

fn encode_val(w: &mut W, v: &ExportJsonVal<'_>) {
    use ExportJsonVal::*;
    match v {
        Metadata(m) => {
            w.0.push(tag::META);
            w.s(&m.lean.version);
            w.s(&m.lean.githash);
            w.s(&m.exporter.name);
            w.s(&m.exporter.version);
            w.s(&m.format.version);
        }
        NameStr { pre, str } => {
            w.0.push(tag::NAME_STR);
            w.u(*pre as u64);
            w.s(str);
        }
        NameNum { pre, i } => {
            w.0.push(tag::NAME_NUM);
            w.u(*pre as u64);
            w.u(*i as u64);
        }
        LevelSucc(l) => {
            w.0.push(tag::LVL_SUCC);
            w.u(*l as u64);
        }
        LevelMax([l, r]) => {
            w.0.push(tag::LVL_MAX);
            w.u(*l as u64);
            w.u(*r as u64);
        }
        LevelIMax([l, r]) => {
            w.0.push(tag::LVL_IMAX);
            w.u(*l as u64);
            w.u(*r as u64);
        }
        LevelParam(n) => {
            w.0.push(tag::LVL_PARAM);
            w.u(*n as u64);
        }
        NatLit(n) => {
            w.0.push(tag::NAT_LIT);
            w.bytes(&n.to_bytes_le());
        }
        StrLit(s) => {
            w.0.push(tag::STR_LIT);
            w.s(s);
        }
        ExprMData { expr, .. } => {
            w.0.push(tag::MDATA);
            w.u(*expr as u64);
        }
        ExprLet { name, ty, value, body, nondep } => {
            w.0.push(tag::LET);
            for x in [name, ty, value, body] {
                w.u(*x as u64)
            }
            w.b(*nondep);
        }
        ExprConst { name, levels } => {
            w.0.push(tag::CONST);
            w.u(*name as u64);
            w.v(levels);
        }
        ExprApp { fun, arg } => {
            w.0.push(tag::APP);
            w.u(*fun as u64);
            w.u(*arg as u64);
        }
        ExprPi { binder_name, binder_type, body, binder_info } | ExprLambda { binder_name, binder_type, body, binder_info } => {
            w.0.push(if matches!(v, ExprPi { .. }) { tag::PI } else { tag::LAM });
            w.u(*binder_name as u64);
            w.u(*binder_type as u64);
            w.u(*body as u64);
            w.binder(*binder_info);
        }
        ExprProj { type_name, idx, structure } => {
            w.0.push(tag::PROJ);
            w.u(*type_name as u64);
            w.u(*idx as u64);
            w.u(*structure as u64);
        }
        ExprSort(l) => {
            w.0.push(tag::SORT);
            w.u(*l as u64);
        }
        ExprBVar(i) => {
            w.0.push(tag::BVAR);
            w.u(*i as u64);
        }
        Axiom { name, uparams, ty, is_unsafe } => {
            w.0.push(tag::AXIOM);
            w.u(*name as u64);
            w.v(uparams);
            w.u(*ty as u64);
            w.b(*is_unsafe);
        }
        Thm { name, uparams, ty, value } => {
            w.0.push(tag::THM);
            w.u(*name as u64);
            w.v(uparams);
            w.u(*ty as u64);
            w.u(*value as u64);
        }
        Defn { name, uparams, ty, value, hint, safety } => {
            w.0.push(tag::DEFN);
            w.u(*name as u64);
            w.v(uparams);
            w.u(*ty as u64);
            w.u(*value as u64);
            match hint {
                ReducibilityHint::Opaque => w.0.push(0),
                ReducibilityHint::Abbrev => w.0.push(1),
                ReducibilityHint::Regular(h) => {
                    w.0.push(2);
                    w.u(*h as u64)
                }
            }
            w.0.push(match safety {
                DefinitionSafety::Safe => 0,
                DefinitionSafety::Unsafe => 1,
                DefinitionSafety::Partial => 2,
            });
        }
        Opaque { name, uparams, ty, value, is_unsafe } => {
            w.0.push(tag::OPAQUE);
            w.u(*name as u64);
            w.v(uparams);
            w.u(*ty as u64);
            w.u(*value as u64);
            w.b(*is_unsafe);
        }
        Quot { name, uparams, ty, kind } => {
            w.0.push(tag::QUOT);
            w.u(*name as u64);
            w.v(uparams);
            w.u(*ty as u64);
            w.0.push(match kind {
                QuotKind::Ty => 0,
                QuotKind::Ctor => 1,
                QuotKind::Lift => 2,
                QuotKind::Ind => 3,
            });
        }
        Inductive { ind_vals, ctor_vals, rec_vals } => {
            w.0.push(tag::INDUCTIVE);
            w.u(ind_vals.len() as u64);
            for t in ind_vals {
                w.u(t.name as u64);
                w.v(&t.uparams);
                w.u(t.ty as u64);
                w.v(&t.all);
                w.v(&t.ctors);
                w.b(t.is_rec);
                w.b(t.is_reflexive);
                w.u(t.num_indices as u64);
                w.u(t.num_nested as u64);
                w.u(t.num_params as u64);
                w.b(t.is_unsafe);
            }
            w.u(ctor_vals.len() as u64);
            for c in ctor_vals {
                w.u(c.name as u64);
                w.v(&c.uparams);
                w.u(c.ty as u64);
                w.b(c.is_unsafe);
                w.u(c.cidx as u64);
                w.u(c.num_params as u64);
                w.u(c.num_fields as u64);
                w.u(c.induct as u64);
            }
            w.u(rec_vals.len() as u64);
            for r in rec_vals {
                w.u(r.name as u64);
                w.v(&r.uparams);
                w.u(r.ty as u64);
                w.b(r.is_unsafe);
                w.u(r.num_params as u64);
                w.u(r.num_indices as u64);
                w.u(r.num_motives as u64);
                w.u(r.num_minors as u64);
                w.u(r.rules.len() as u64);
                for rule in &r.rules {
                    w.u(rule.ctor as u64);
                    w.u(rule.nfields as u64);
                    w.u(rule.rhs as u64);
                }
                w.v(&r.all);
                w.b(r.k);
            }
        }
    }
}

/// NDJSON export -> binary. Fails if a line does not parse or a name/level/expr record's `i`
/// is not the next index of its table (the JSON checker would reject such a file anyway).
pub fn ndjson_to_binary(input: &[u8]) -> Result<Vec<u8>, Box<dyn Error>> {
    let mut w = W(Vec::with_capacity(input.len() / 4));
    w.0.extend_from_slice(MAGIC);
    // Anon and Zero are pre-inserted (LeanDag::new).
    let (mut names, mut levels, mut exprs) = (1u32, 1u32, 0u32);
    let input = input.strip_suffix(b"\n").unwrap_or(input);
    for (n, line) in input.split(|&b| b == b'\n').enumerate() {
        let line = std::str::from_utf8(line)?;
        let ExportJsonObject { val, i } = serde_json::from_str::<ExportJsonObject>(line)
            .map_err(|e| format!("line {}: {e}", n + 1))?;
        let want = match table_of(&val) {
            Table::Name => { names += 1; Some(BackRef::In(names - 1)) }
            Table::Level => { levels += 1; Some(BackRef::Il(levels - 1)) }
            Table::Expr => { exprs += 1; Some(BackRef::Ie(exprs - 1)) }
            Table::None => None,
        };
        if want.is_some() && i != want {
            return Err(format!("line {}: back-reference {:?}, expected {:?}", n + 1, i, want).into());
        }
        encode_val(&mut w, &val);
    }
    Ok(w.0)
}

// ---------------------------------------------------------------------------------------------
// Decoder (guest side, trusted).

struct R<'b> {
    b: &'b [u8],
    pos: usize,
}

type Res<T> = Result<T, Box<dyn Error>>;

impl<'b> R<'b> {
    fn byte(&mut self) -> Res<u8> {
        let x = *self.b.get(self.pos).ok_or("binary export: unexpected end")?;
        self.pos += 1;
        Ok(x)
    }
    fn u64(&mut self) -> Res<u64> {
        let mut out = 0u64;
        let mut shift = 0u32;
        loop {
            let b = self.byte()?;
            if shift == 63 && b > 1 {
                return Err("binary export: varint overflow".into());
            }
            out |= ((b & 0x7f) as u64) << shift;
            if b & 0x80 == 0 {
                // Reject non-minimal encodings so each integer has one byte form.
                if b == 0 && shift > 0 {
                    return Err("binary export: non-minimal varint".into());
                }
                return Ok(out);
            }
            shift += 7;
            if shift > 63 {
                return Err("binary export: varint overflow".into());
            }
        }
    }
    fn u32(&mut self) -> Res<u32> { Ok(u32::try_from(self.u64()?)?) }
    fn u16(&mut self) -> Res<u16> { Ok(u16::try_from(self.u64()?)?) }
    fn bool(&mut self) -> Res<bool> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err("binary export: bad bool".into()),
        }
    }
    fn len(&mut self) -> Res<usize> {
        let n = usize::try_from(self.u64()?)?;
        // Every item takes at least one byte: bounds allocations by the input size.
        if n > self.b.len() - self.pos {
            return Err("binary export: length past end".into());
        }
        Ok(n)
    }
    fn bytes(&mut self) -> Res<&'b [u8]> {
        let n = self.len()?;
        let s = &self.b[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }
    fn str(&mut self) -> Res<&'b str> { Ok(std::str::from_utf8(self.bytes()?)?) }
    fn cow(&mut self) -> Res<Cow<'b, str>> { Ok(Cow::Borrowed(self.str()?)) }
    fn v(&mut self) -> Res<Vec<u32>> {
        let n = self.len()?;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.u32()?)
        }
        Ok(out)
    }
    fn v_into(&mut self, out: &mut Vec<u32>) -> Res<()> {
        let n = self.len()?;
        out.clear();
        for _ in 0..n {
            out.push(self.u32()?);
        }
        Ok(())
    }
    fn binder(&mut self) -> Res<BinderStyle> {
        Ok(match self.byte()? {
            0 => BinderStyle::Default,
            1 => BinderStyle::Implicit,
            2 => BinderStyle::StrictImplicit,
            3 => BinderStyle::InstanceImplicit,
            _ => return Err("binary export: bad binder info".into()),
        })
    }

    fn val(&mut self) -> Res<ExportJsonVal<'b>> {
        use ExportJsonVal::*;
        let t = self.byte()?;
        Ok(match t {
            tag::META => Metadata(FileMeta {
                lean: LeanMeta { version: self.cow()?, githash: self.cow()? },
                exporter: ExporterMeta { name: self.cow()?, version: self.cow()? },
                format: FormatMeta { version: self.cow()? },
            }),
            tag::NAME_STR => NameStr { pre: self.u32()?, str: self.cow()? },
            tag::NAME_NUM => NameNum { pre: self.u32()?, i: self.u32()? },
            tag::LVL_SUCC => LevelSucc(self.u32()?),
            tag::LVL_MAX => LevelMax([self.u32()?, self.u32()?]),
            tag::LVL_IMAX => LevelIMax([self.u32()?, self.u32()?]),
            tag::LVL_PARAM => LevelParam(self.u32()?),
            tag::NAT_LIT => NatLit(BigUint::from_bytes_le(self.bytes()?)),
            tag::STR_LIT => StrLit(self.cow()?),
            tag::MDATA => ExprMData { expr: self.u32()?, data: serde_json::Value::Null },
            tag::LET => ExprLet {
                name: self.u32()?,
                ty: self.u32()?,
                value: self.u32()?,
                body: self.u32()?,
                nondep: self.bool()?,
            },
            tag::CONST => ExprConst { name: self.u32()?, levels: self.v()? },
            tag::APP => ExprApp { fun: self.u32()?, arg: self.u32()? },
            tag::PI => ExprPi {
                binder_name: self.u32()?,
                binder_type: self.u32()?,
                body: self.u32()?,
                binder_info: self.binder()?,
            },
            tag::LAM => ExprLambda {
                binder_name: self.u32()?,
                binder_type: self.u32()?,
                body: self.u32()?,
                binder_info: self.binder()?,
            },
            tag::PROJ => ExprProj {
                type_name: self.u32()?,
                idx: self.u32()?,
                structure: self.u32()?,
            },
            tag::SORT => ExprSort(self.u32()?),
            tag::BVAR => ExprBVar(self.u16()?),
            tag::AXIOM => Axiom { name: self.u32()?, uparams: self.v()?, ty: self.u32()?, is_unsafe: self.bool()? },
            tag::THM => Thm { name: self.u32()?, uparams: self.v()?, ty: self.u32()?, value: self.u32()? },
            tag::DEFN => Defn {
                name: self.u32()?,
                uparams: self.v()?,
                ty: self.u32()?,
                value: self.u32()?,
                hint: match self.byte()? {
                    0 => ReducibilityHint::Opaque,
                    1 => ReducibilityHint::Abbrev,
                    2 => ReducibilityHint::Regular(self.u32()?),
                    _ => return Err("binary export: bad hint".into()),
                },
                safety: match self.byte()? {
                    0 => DefinitionSafety::Safe,
                    1 => DefinitionSafety::Unsafe,
                    2 => DefinitionSafety::Partial,
                    _ => return Err("binary export: bad safety".into()),
                },
            },
            tag::OPAQUE => Opaque {
                name: self.u32()?,
                uparams: self.v()?,
                ty: self.u32()?,
                value: self.u32()?,
                is_unsafe: self.bool()?,
            },
            tag::QUOT => Quot {
                name: self.u32()?,
                uparams: self.v()?,
                ty: self.u32()?,
                kind: match self.byte()? {
                    0 => QuotKind::Ty,
                    1 => QuotKind::Ctor,
                    2 => QuotKind::Lift,
                    3 => QuotKind::Ind,
                    _ => return Err("binary export: bad quot kind".into()),
                },
            },
            tag::INDUCTIVE => {
                let n = self.len()?;
                let mut ind_vals = Vec::with_capacity(n);
                for _ in 0..n {
                    ind_vals.push(IndInfo {
                        name: self.u32()?,
                        uparams: self.v()?,
                        ty: self.u32()?,
                        all: self.v()?,
                        ctors: self.v()?,
                        is_rec: self.bool()?,
                        is_reflexive: self.bool()?,
                        num_indices: self.u16()?,
                        num_nested: self.u16()?,
                        num_params: self.u16()?,
                        is_unsafe: self.bool()?,
                    })
                }
                let n = self.len()?;
                let mut ctor_vals = Vec::with_capacity(n);
                for _ in 0..n {
                    ctor_vals.push(Constructor {
                        name: self.u32()?,
                        uparams: self.v()?,
                        ty: self.u32()?,
                        is_unsafe: self.bool()?,
                        cidx: self.u16()?,
                        num_params: self.u16()?,
                        num_fields: self.u16()?,
                        induct: self.u32()?,
                    })
                }
                let n = self.len()?;
                let mut rec_vals = Vec::with_capacity(n);
                for _ in 0..n {
                    let name = self.u32()?;
                    let uparams = self.v()?;
                    let ty = self.u32()?;
                    let is_unsafe = self.bool()?;
                    let num_params = self.u16()?;
                    let num_indices = self.u16()?;
                    let num_motives = self.u16()?;
                    let num_minors = self.u16()?;
                    let m = self.len()?;
                    let mut rules = Vec::with_capacity(m);
                    for _ in 0..m {
                        rules.push(RecursorRule { ctor: self.u32()?, nfields: self.u16()?, rhs: self.u32()? })
                    }
                    rec_vals.push(Recursor {
                        name,
                        uparams,
                        ty,
                        is_unsafe,
                        num_params,
                        num_indices,
                        num_motives,
                        num_minors,
                        rules,
                        all: self.v()?,
                        k: self.bool()?,
                    })
                }
                Inductive { ind_vals, ctor_vals, rec_vals }
            }
            _ => return Err(format!("binary export: unknown tag {t}").into()),
        })
    }
}

/// Fast allocation-free 1-pass scan over an `NDBX\x01` buffer to count exact table sizes so
/// `LeanDag` and `declars` allocate once with zero `2x` growth reallocations or fragmentation.
/// Returns `None` on malformed bytes, letting `parse_export_binary`'s main loop produce the exact
/// validation error.
fn prescan_counts(bytes: &[u8]) -> Option<crate::util::DagCapacities> {
    if !bytes.starts_with(MAGIC) {
        return None;
    }
    struct S<'b> {
        b: &'b [u8],
        pos: usize,
    }
    impl<'b> S<'b> {
        #[inline]
        fn byte(&mut self) -> Option<u8> {
            let x = *self.b.get(self.pos)?;
            self.pos += 1;
            Some(x)
        }
        #[inline]
        fn u(&mut self) -> Option<u64> {
            let mut out = 0u64;
            let mut shift = 0u32;
            loop {
                let b = self.byte()?;
                if shift == 63 && b > 1 {
                    return None;
                }
                out |= ((b & 0x7f) as u64) << shift;
                if b & 0x80 == 0 {
                    return Some(out);
                }
                shift += 7;
                if shift > 63 {
                    return None;
                }
            }
        }
        #[inline]
        fn len(&mut self) -> Option<usize> {
            let n = usize::try_from(self.u()?).ok()?;
            if n > self.b.len() - self.pos {
                return None;
            }
            Some(n)
        }
        #[inline]
        fn bytes(&mut self) -> Option<usize> {
            let n = self.len()?;
            self.pos += n;
            Some(n)
        }
        #[inline]
        fn v(&mut self) -> Option<()> {
            let n = self.len()?;
            for _ in 0..n {
                self.u()?;
            }
            Some(())
        }
    }

    let mut s = S { b: bytes, pos: MAGIC.len() };
    // `Anon` and `Zero` occupy slot 0 of `names` and `levels`.
    let mut caps = crate::util::DagCapacities {
        names: 1,
        levels: 1,
        ..Default::default()
    };
    while s.pos < s.b.len() {
        match s.byte()? {
            tag::META => {
                for _ in 0..5 {
                    s.bytes()?;
                }
            }
            tag::NAME_STR => {
                s.u()?;
                caps.string_bytes += s.bytes()?;
                caps.names += 1;
                caps.strings += 1;
            }
            tag::NAME_NUM => {
                s.u()?;
                s.u()?;
                caps.names += 1;
            }
            tag::LVL_SUCC | tag::LVL_PARAM => {
                s.u()?;
                caps.levels += 1;
            }
            tag::LVL_MAX | tag::LVL_IMAX => {
                s.u()?;
                s.u()?;
                caps.levels += 1;
            }
            tag::NAT_LIT => {
                s.bytes()?;
                caps.exprs += 1;
                caps.bignums += 1;
            }
            tag::STR_LIT => {
                caps.string_bytes += s.bytes()?;
                caps.exprs += 1;
                caps.strings += 1;
            }
            tag::MDATA => {
                s.u()?;
            }
            tag::LET => {
                for _ in 0..4 {
                    s.u()?;
                }
                s.byte()?;
                caps.exprs += 1;
            }
            tag::CONST => {
                s.u()?;
                s.v()?;
                caps.exprs += 1;
            }
            tag::APP => {
                s.u()?;
                s.u()?;
                caps.exprs += 1;
            }
            tag::PI | tag::LAM => {
                s.u()?;
                s.u()?;
                s.u()?;
                s.byte()?;
                caps.exprs += 1;
            }
            tag::PROJ => {
                s.u()?;
                s.u()?;
                s.u()?;
                caps.exprs += 1;
            }
            tag::SORT | tag::BVAR => {
                s.u()?;
                caps.exprs += 1;
            }
            tag::AXIOM => {
                s.u()?;
                s.v()?;
                s.u()?;
                s.byte()?;
                caps.declars += 1;
            }
            tag::THM => {
                s.u()?;
                s.v()?;
                s.u()?;
                s.u()?;
                caps.declars += 1;
            }
            tag::DEFN => {
                s.u()?;
                s.v()?;
                s.u()?;
                s.u()?;
                if s.byte()? == 2 {
                    s.u()?;
                }
                s.byte()?;
                caps.declars += 1;
            }
            tag::OPAQUE => {
                s.u()?;
                s.v()?;
                s.u()?;
                s.u()?;
                s.byte()?;
                caps.declars += 1;
            }
            tag::QUOT => {
                s.u()?;
                s.v()?;
                s.u()?;
                s.byte()?;
                caps.declars += 1;
            }
            tag::INDUCTIVE => {
                let n_ind = s.len()?;
                for _ in 0..n_ind {
                    s.u()?;
                    s.v()?;
                    s.u()?;
                    s.v()?;
                    s.v()?;
                    s.byte()?;
                    s.byte()?;
                    s.u()?;
                    s.u()?;
                    s.u()?;
                    s.byte()?;
                }
                let n_ctor = s.len()?;
                for _ in 0..n_ctor {
                    s.u()?;
                    s.v()?;
                    s.u()?;
                    s.byte()?;
                    s.u()?;
                    s.u()?;
                    s.u()?;
                    s.u()?;
                }
                let n_rec = s.len()?;
                for _ in 0..n_rec {
                    s.u()?;
                    s.v()?;
                    s.u()?;
                    s.byte()?;
                    s.u()?;
                    s.u()?;
                    s.u()?;
                    s.u()?;
                    let m = s.len()?;
                    for _ in 0..m {
                        s.u()?;
                        s.u()?;
                        s.u()?;
                    }
                    s.v()?;
                    s.byte()?;
                }
                caps.declars += n_ind + n_ctor + n_rec;
            }
            _ => return None,
        }
    }
    Some(caps)
}

/// Binary counterpart of [`parse_export_file`]: same records, same `Parser::apply`, same
/// post-processing, so the resulting `ExportFile` is identical to the JSON path's. Also returns
/// the format version of the first record, which must be the metadata record. An unsafe or
/// partial declaration is an error here, before `apply` would exit the process on it.
pub fn parse_export_binary<'p>(
    bytes: &[u8],
    config: Config,
) -> Result<(crate::util::ExportFile<'p>, Vec<String>, String), Box<dyn Error>> {
    use ExportJsonVal::*;
    if !bytes.starts_with(MAGIC) {
        return Err("binary export: bad magic".into());
    }
    let caps = prescan_counts(bytes).unwrap_or_default();
    let mut parser = Parser::with_capacities(&[][..], config, caps);
    let mut r = R { b: bytes, pos: MAGIC.len() };
    let mut u32_buf: Vec<u32> = Vec::with_capacity(16);
    let mut format_version: Option<String> = None;
    while r.pos < bytes.len() {
        let t = r.byte()?;
        if format_version.is_none() && t != tag::META {
            return Err("binary export: first record is not metadata".into());
        }
        match t {
            tag::META => {
                let meta = FileMeta {
                    lean: LeanMeta { version: r.cow()?, githash: r.cow()? },
                    exporter: ExporterMeta { name: r.cow()?, version: r.cow()? },
                    format: FormatMeta { version: r.cow()? },
                };
                if format_version.is_none() {
                    format_version = Some(meta.format.version.to_string());
                }
                parser.apply(Metadata(meta), None)?;
            }
            tag::NAME_STR => {
                let pre = r.u32()?;
                let s = r.str()?;
                let i = Some(BackRef::In(u32::try_from(parser.dag.names.len())?));
                parser.apply_name_str(pre, s, i);
            }
            tag::NAME_NUM => {
                let pre = r.u32()?;
                let num = r.u32()?;
                let i = Some(BackRef::In(u32::try_from(parser.dag.names.len())?));
                parser.apply_name_num(pre, num, i);
            }
            tag::LVL_SUCC => {
                let l = r.u32()?;
                let i = Some(BackRef::Il(u32::try_from(parser.dag.levels.len())?));
                parser.apply_level_succ(l, i);
            }
            tag::LVL_MAX => {
                let l = r.u32()?;
                let rr = r.u32()?;
                let i = Some(BackRef::Il(u32::try_from(parser.dag.levels.len())?));
                parser.apply_level_max(l, rr, i);
            }
            tag::LVL_IMAX => {
                let l = r.u32()?;
                let rr = r.u32()?;
                let i = Some(BackRef::Il(u32::try_from(parser.dag.levels.len())?));
                parser.apply_level_imax(l, rr, i);
            }
            tag::LVL_PARAM => {
                let n = r.u32()?;
                let i = Some(BackRef::Il(u32::try_from(parser.dag.levels.len())?));
                parser.apply_level_param(n, i);
            }
            tag::NAT_LIT => {
                let n = BigUint::from_bytes_le(r.bytes()?);
                let i = Some(BackRef::Ie(u32::try_from(parser.dag.exprs.len())?));
                parser.apply_nat_lit(n, i)?;
            }
            tag::STR_LIT => {
                let s = r.str()?;
                let i = Some(BackRef::Ie(u32::try_from(parser.dag.exprs.len())?));
                parser.apply_str_lit(s, i)?;
            }
            tag::MDATA => {
                let expr = r.u32()?;
                let i = Some(BackRef::Ie(u32::try_from(parser.dag.exprs.len())?));
                parser.apply(ExprMData { expr, data: serde_json::Value::Null }, i)?;
            }
            tag::LET => {
                let name = r.u32()?;
                let ty = r.u32()?;
                let value = r.u32()?;
                let body = r.u32()?;
                let nondep = r.bool()?;
                let i = Some(BackRef::Ie(u32::try_from(parser.dag.exprs.len())?));
                parser.apply_expr_let(name, ty, value, body, nondep, i);
            }
            tag::CONST => {
                let name = r.u32()?;
                r.v_into(&mut u32_buf)?;
                let i = Some(BackRef::Ie(u32::try_from(parser.dag.exprs.len())?));
                parser.apply_expr_const(name, &u32_buf, i);
            }
            tag::APP => {
                let fun = r.u32()?;
                let arg = r.u32()?;
                let i = Some(BackRef::Ie(u32::try_from(parser.dag.exprs.len())?));
                parser.apply_expr_app(fun, arg, i);
            }
            tag::PI => {
                let binder_name = r.u32()?;
                let binder_type = r.u32()?;
                let body = r.u32()?;
                let binder_info = r.binder()?;
                let i = Some(BackRef::Ie(u32::try_from(parser.dag.exprs.len())?));
                parser.apply_expr_pi(binder_name, binder_type, binder_info, body, i);
            }
            tag::LAM => {
                let binder_name = r.u32()?;
                let binder_type = r.u32()?;
                let body = r.u32()?;
                let binder_info = r.binder()?;
                let i = Some(BackRef::Ie(u32::try_from(parser.dag.exprs.len())?));
                parser.apply_expr_lambda(binder_name, binder_type, binder_info, body, i);
            }
            tag::PROJ => {
                let type_name = r.u32()?;
                let idx = r.u32()?;
                let structure = r.u32()?;
                let i = Some(BackRef::Ie(u32::try_from(parser.dag.exprs.len())?));
                parser.apply_expr_proj(type_name, idx, structure, i);
            }
            tag::SORT => {
                let l = r.u32()?;
                let i = Some(BackRef::Ie(u32::try_from(parser.dag.exprs.len())?));
                parser.apply_expr_sort(l, i);
            }
            tag::BVAR => {
                let idx = r.u16()?;
                let i = Some(BackRef::Ie(u32::try_from(parser.dag.exprs.len())?));
                parser.apply_expr_bvar(idx, i);
            }
            tag::AXIOM => {
                let name = r.u32()?;
                r.v_into(&mut u32_buf)?;
                let ty = r.u32()?;
                let is_unsafe = r.bool()?;
                if is_unsafe {
                    return Err(Box::new(UnsafeRecord));
                }
                parser.apply_axiom(name, ty, &u32_buf, is_unsafe)?;
            }
            tag::THM => {
                let name = r.u32()?;
                r.v_into(&mut u32_buf)?;
                let ty = r.u32()?;
                let value = r.u32()?;
                parser.apply_thm(name, ty, &u32_buf, value);
            }
            tag::DEFN => {
                let name = r.u32()?;
                r.v_into(&mut u32_buf)?;
                let ty = r.u32()?;
                let value = r.u32()?;
                let hint = match r.byte()? {
                    0 => ReducibilityHint::Opaque,
                    1 => ReducibilityHint::Abbrev,
                    2 => ReducibilityHint::Regular(r.u32()?),
                    _ => return Err("binary export: bad hint".into()),
                };
                let safety = match r.byte()? {
                    0 => DefinitionSafety::Safe,
                    1 => DefinitionSafety::Unsafe,
                    2 => DefinitionSafety::Partial,
                    _ => return Err("binary export: bad safety".into()),
                };
                if safety != DefinitionSafety::Safe {
                    return Err(Box::new(UnsafeRecord));
                }
                parser.apply_defn(name, ty, &u32_buf, value, hint, safety);
            }
            tag::OPAQUE => {
                let name = r.u32()?;
                r.v_into(&mut u32_buf)?;
                let ty = r.u32()?;
                let value = r.u32()?;
                let is_unsafe = r.bool()?;
                if is_unsafe {
                    return Err(Box::new(UnsafeRecord));
                }
                parser.apply_opaque(name, ty, &u32_buf, value, is_unsafe);
            }
            tag::QUOT => {
                let name = r.u32()?;
                r.v_into(&mut u32_buf)?;
                let ty = r.u32()?;
                let _kind = match r.byte()? {
                    0 => QuotKind::Ty,
                    1 => QuotKind::Ctor,
                    2 => QuotKind::Lift,
                    3 => QuotKind::Ind,
                    _ => return Err("binary export: bad quot kind".into()),
                };
                parser.apply_quot(name, ty, &u32_buf);
            }
            tag::INDUCTIVE => {
                r.pos -= 1;
                let val = r.val()?;
                if let Inductive { ind_vals, ctor_vals, rec_vals } = &val {
                    if ind_vals.iter().any(|t| t.is_unsafe)
                        || ctor_vals.iter().any(|c| c.is_unsafe)
                        || rec_vals.iter().any(|r| r.is_unsafe)
                    {
                        return Err(Box::new(UnsafeRecord));
                    }
                }
                parser.apply(val, None)?;
            }
            _ => return Err(format!("binary export: unknown tag {t}").into()),
        }
        parser.line_num += 1;
    }
    let format_version = format_version.ok_or("binary export: no records")?;
    let (ef, skipped) = parser.finish()?;
    Ok((ef, skipped, format_version))
}

/// Field-by-field equality of two parsed exports (a test helper: both front ends must build the
/// identical environment). Returns the first difference.
pub fn same_export(a: &crate::util::ExportFile<'_>, b: &crate::util::ExportFile<'_>) -> Result<(), String> {
    fn eq<T: PartialEq>(what: &str, x: impl ExactSizeIterator<Item = T>, y: impl ExactSizeIterator<Item = T>) -> Result<(), String> {
        if x.len() != y.len() {
            return Err(format!("{what}: length {} vs {}", x.len(), y.len()));
        }
        for (i, (p, q)) in x.zip(y).enumerate() {
            if p != q {
                return Err(format!("{what}: first difference at index {i}"));
            }
        }
        Ok(())
    }
    eq("names", a.dag.names.iter(), b.dag.names.iter())?;
    eq("levels", a.dag.levels.iter(), b.dag.levels.iter())?;
    eq("exprs", a.dag.exprs.iter(), b.dag.exprs.iter())?;
    eq("uparams", a.dag.uparams.iter(), b.dag.uparams.iter())?;
    eq("strings", a.dag.strings.iter(), b.dag.strings.iter())?;
    match (&a.dag.bignums, &b.dag.bignums) {
        (Some(x), Some(y)) => eq("bignums", x.iter(), y.iter())?,
        (None, None) => {}
        _ => return Err("bignums: presence differs".into()),
    }
    eq("declars", a.declars.iter(), b.declars.iter())?;
    if a.notations.len() != b.notations.len() {
        return Err("notations differ".into());
    }
    if format!("{:?}", a.name_cache) != format!("{:?}", b.name_cache) {
        return Err("name_cache differs".into());
    }
    if a.mutual_block_sizes != b.mutual_block_sizes {
        return Err("mutual_block_sizes differ".into());
    }
    if a.ind_name_to_recursor_names != b.ind_name_to_recursor_names {
        return Err("ind_name_to_recursor_names differ".into());
    }
    Ok(())
}
