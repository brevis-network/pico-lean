//! The binary export (`NDBX`, `vendor/nanoda_lib/src/parser/binary.rs`) read for con-ron.
//!
//! The format has one record for each line of the NDJSON export, in the same order. Each is
//! decoded into the record con-ron's own scanner produces for that line (`LineRec`) and handed to
//! con-ron's record builder `export_c::apply_line`, so everything after the bytes is con-ron's
//! own path. This decoder is written independently of nanoda's: the two checkers read the same
//! bytes with two readers.

use con_ron_core::{
    arena::{env::IDeclaration, monad::AState, store::PersTier},
    frontend::{
        export_c,
        scan_records::{
            BinderInfoRec, CVRec, DeclRec, ExprRec, HintsRec, IndCtorRec, IndRecRec, IndTypeRec,
            LevelRec, LineRec, NameRec, RuleRec,
        },
    },
};

use crate::driver::describe;

const MAGIC: &[u8; 5] = b"NDBX\x01";

/// Decode a binary export into con-ron's store; the file's declaration records, in file order.
pub fn read_binary(
    pers: &PersTier,
    st: &mut AState,
    export_bin: &[u8],
) -> Result<Vec<IDeclaration>, String> {
    let mut parse =
        export_c::state_d_init(pers, &mut st.store).map_err(|e| describe("parse state", &e))?;
    let mut r = Reader::new(export_bin)?;
    let mut line: u64 = 0;
    while r.pos < r.b.len() {
        let rec = r.record()?;
        export_c::apply_line(pers, st, &mut parse, &rec, line).map_err(|e| {
            let (e, l) = export_c::line_err_to_check(e, line);
            format!("{} (record {l})", describe("parse", &e))
        })?;
        line += 1;
    }
    Ok(export_c::parse_result_of_state(parse).decls)
}

type Res<T> = Result<T, String>;

fn bad<T>(what: &str) -> Res<T> {
    Err(format!("binary export: {what}"))
}

fn points(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

struct Reader<'b> {
    b: &'b [u8],
    pos: usize,
    // The next free index of each table: a record's index is implicit in the format.
    names: u64,
    levels: u64,
    exprs: u64,
}

impl<'b> Reader<'b> {
    fn new(b: &'b [u8]) -> Res<Self> {
        if !b.starts_with(MAGIC) {
            return bad("bad magic");
        }
        // Name 0 is the anonymous name and level 0 is zero; expressions start at 0.
        Ok(Reader {
            b,
            pos: MAGIC.len(),
            names: 1,
            levels: 1,
            exprs: 0,
        })
    }

    fn byte(&mut self) -> Res<u8> {
        let Some(&x) = self.b.get(self.pos) else {
            return bad("unexpected end");
        };
        self.pos += 1;
        Ok(x)
    }

    /// Minimal LEB128, as the encoder writes it.
    fn u64(&mut self) -> Res<u64> {
        let mut out = 0u64;
        let mut shift = 0u32;
        loop {
            let b = self.byte()?;
            if shift == 63 && b > 1 {
                return bad("varint overflow");
            }
            out |= ((b & 0x7f) as u64) << shift;
            if b & 0x80 == 0 {
                if b == 0 && shift > 0 {
                    return bad("non-minimal varint");
                }
                return Ok(out);
            }
            shift += 7;
            if shift > 63 {
                return bad("varint overflow");
            }
        }
    }

    fn u32(&mut self) -> Res<u64> {
        let x = self.u64()?;
        if x > u32::MAX as u64 {
            return bad("index out of range");
        }
        Ok(x)
    }

    fn u16(&mut self) -> Res<u64> {
        let x = self.u64()?;
        if x > u16::MAX as u64 {
            return bad("count out of range");
        }
        Ok(x)
    }

    fn flag(&mut self) -> Res<bool> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => bad("bad bool"),
        }
    }

    /// A length; every item takes at least one byte, so it is bounded by what is left.
    fn len(&mut self) -> Res<usize> {
        let n = self.u64()?;
        if n > (self.b.len() - self.pos) as u64 {
            return bad("length past end");
        }
        Ok(n as usize)
    }

    fn bytes(&mut self) -> Res<&'b [u8]> {
        let n = self.len()?;
        let s = &self.b[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }

    fn str(&mut self) -> Res<&'b str> {
        std::str::from_utf8(self.bytes()?).or_else(|_| bad("a string is not UTF-8"))
    }

    fn indices(&mut self) -> Res<Vec<u64>> {
        let n = self.len()?;
        (0..n).map(|_| self.u32()).collect()
    }

    fn binder(&mut self) -> Res<BinderInfoRec> {
        Ok(match self.byte()? {
            0 => BinderInfoRec::Default,
            1 => BinderInfoRec::Implicit,
            2 => BinderInfoRec::StrictImplicit,
            3 => BinderInfoRec::InstImplicit,
            _ => return bad("bad binder info"),
        })
    }

    fn cv(&mut self) -> Res<CVRec> {
        Ok(CVRec {
            name: self.u32()?,
            level_params: self.indices()?,
            ty: self.u32()?,
        })
    }

    fn name(&mut self, n: NameRec) -> LineRec {
        self.names += 1;
        LineRec::Name(self.names - 1, n)
    }

    fn level(&mut self, l: LevelRec) -> LineRec {
        self.levels += 1;
        LineRec::Level(self.levels - 1, l)
    }

    fn expr(&mut self, e: ExprRec) -> LineRec {
        self.exprs += 1;
        LineRec::Expr(self.exprs - 1, e)
    }

    /// One record. Tags and field order are those of nanoda's `binary.rs`.
    fn record(&mut self) -> Res<LineRec> {
        let tag = self.byte()?;
        Ok(match tag {
            // The metadata record: five strings. con-ron reads nothing in it, and requires it
            // first (`apply_line`).
            0 => {
                for _ in 0..5 {
                    self.str()?;
                }
                LineRec::Header
            }
            1 => {
                let pre = self.u32()?;
                let s = points(self.str()?);
                self.name(NameRec::Str(pre, s))
            }
            2 => {
                let (pre, i) = (self.u32()?, self.u32()?);
                self.name(NameRec::Num(pre, i))
            }
            3 => {
                let l = self.u32()?;
                self.level(LevelRec::Succ(l))
            }
            4 => {
                let (l, r) = (self.u32()?, self.u32()?);
                self.level(LevelRec::Max(l, r))
            }
            5 => {
                let (l, r) = (self.u32()?, self.u32()?);
                self.level(LevelRec::Imax(l, r))
            }
            6 => {
                let n = self.u32()?;
                self.level(LevelRec::Param(n))
            }
            7 => {
                let digits = le_bytes_to_decimal(self.bytes()?);
                self.expr(ExprRec::NatVal(digits))
            }
            8 => {
                let s = points(self.str()?);
                self.expr(ExprRec::StrVal(s))
            }
            // Lean's exporter writes metadata nodes only when asked to, and con-ron has no
            // record for them.
            9 => return bad("an mdata record, which con-ron does not read"),
            10 => {
                let (name, ty, value, body, nondep) = (
                    self.u32()?,
                    self.u32()?,
                    self.u32()?,
                    self.u32()?,
                    self.flag()?,
                );
                self.expr(ExprRec::LetE(name, ty, value, body, nondep))
            }
            11 => {
                let (name, levels) = (self.u32()?, self.indices()?);
                self.expr(ExprRec::Const(name, levels))
            }
            12 => {
                let (f, a) = (self.u32()?, self.u32()?);
                self.expr(ExprRec::App(f, a))
            }
            13 | 14 => {
                let (name, ty, body, info) =
                    (self.u32()?, self.u32()?, self.u32()?, self.binder()?);
                self.expr(if tag == 13 {
                    ExprRec::ForallE(name, info, ty, body)
                } else {
                    ExprRec::Lam(name, info, ty, body)
                })
            }
            15 => {
                let (type_name, idx, structure) = (self.u32()?, self.u64()?, self.u32()?);
                self.expr(ExprRec::Proj(type_name, idx, structure))
            }
            16 => {
                let l = self.u32()?;
                self.expr(ExprRec::Sort(l))
            }
            17 => {
                let i = self.u16()?;
                self.expr(ExprRec::Bvar(i))
            }
            18 => {
                let (cv, is_unsafe) = (self.cv()?, self.flag()?);
                LineRec::Decl(DeclRec::Ax(cv, is_unsafe))
            }
            19 => {
                let (cv, value) = (self.cv()?, self.u32()?);
                LineRec::Decl(DeclRec::Thm(cv, value))
            }
            20 => {
                let (cv, value) = (self.cv()?, self.u32()?);
                let hints = match self.byte()? {
                    0 => HintsRec::Opaque,
                    1 => HintsRec::Abbrev,
                    2 => HintsRec::Regular(self.u32()?),
                    _ => return bad("bad hint"),
                };
                // con-ron takes the safety as the export spells it and declines what is not safe.
                let safety = match self.byte()? {
                    0 => "safe",
                    1 => "unsafe",
                    2 => "partial",
                    _ => return bad("bad safety"),
                };
                LineRec::Decl(DeclRec::Defn(cv, value, hints, points(safety)))
            }
            21 => {
                let (cv, value, is_unsafe) = (self.cv()?, self.u32()?, self.flag()?);
                LineRec::Decl(DeclRec::Opaq(cv, value, is_unsafe))
            }
            22 => {
                let cv = self.cv()?;
                let kind = match self.byte()? {
                    0 => "type",
                    1 => "ctor",
                    2 => "lift",
                    3 => "ind",
                    _ => return bad("bad quot kind"),
                };
                LineRec::Decl(DeclRec::Quot(cv, points(kind)))
            }
            23 => self.inductive()?,
            _ => return Err(format!("binary export: unknown tag {tag}")),
        })
    }

    fn inductive(&mut self) -> Res<LineRec> {
        let n = self.len()?;
        let mut types = Vec::with_capacity(n);
        for _ in 0..n {
            let cv = self.cv()?;
            let all = self.indices()?;
            let ctors = self.indices()?;
            let is_rec = self.flag()?;
            // con-ron has no use for `isReflexive`.
            let _is_reflexive = self.flag()?;
            let (num_indices, num_nested, num_params) = (self.u16()?, self.u16()?, self.u16()?);
            let is_unsafe = self.flag()?;
            types.push(IndTypeRec {
                cv,
                ctors,
                is_rec,
                is_unsafe,
                num_indices,
                num_nested,
                num_params,
                all,
                // The feature flags of export format 3.2.0; format 3.1.0 has none.
                is_impredicative: None,
                is_k: None,
                has_projections: None,
                has_eta: None,
                has_large_elim: None,
            });
        }
        let n = self.len()?;
        let mut ctors = Vec::with_capacity(n);
        for _ in 0..n {
            let cv = self.cv()?;
            let is_unsafe = self.flag()?;
            let (cidx, num_params, num_fields, induct) =
                (self.u16()?, self.u16()?, self.u16()?, self.u32()?);
            ctors.push(IndCtorRec {
                cv,
                is_unsafe,
                num_fields,
                num_params,
                cidx: Some(cidx),
                induct: Some(induct),
            });
        }
        let n = self.len()?;
        let mut recs = Vec::with_capacity(n);
        for _ in 0..n {
            let cv = self.cv()?;
            let is_unsafe = self.flag()?;
            let (num_params, num_indices, num_motives, num_minors) =
                (self.u16()?, self.u16()?, self.u16()?, self.u16()?);
            let m = self.len()?;
            let mut rules = Vec::with_capacity(m);
            for _ in 0..m {
                rules.push(RuleRec {
                    ctor: self.u32()?,
                    nfields: self.u16()?,
                    rhs: self.u32()?,
                });
            }
            let all = self.indices()?;
            let k = self.flag()?;
            recs.push(IndRecRec {
                cv,
                is_unsafe,
                k,
                num_indices,
                num_minors,
                num_motives,
                num_params,
                rules,
                all,
            });
        }
        Ok(LineRec::Decl(DeclRec::Ind(types, ctors, recs)))
    }
}

/// con-ron's record carries a `Nat` literal as the decimal digits of the NDJSON line; the binary
/// export carries the magnitude as little-endian bytes. Schoolbook conversion, quadratic in the
/// literal's length.
fn le_bytes_to_decimal(b: &[u8]) -> Vec<u8> {
    let mut limbs: Vec<u32> = b
        .chunks(4)
        .map(|c| {
            let mut x = [0u8; 4];
            x[..c.len()].copy_from_slice(c);
            u32::from_le_bytes(x)
        })
        .collect();
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    if limbs.is_empty() {
        return b"0".to_vec();
    }
    // Base 10^9 digits, least significant first.
    let mut chunks: Vec<u32> = Vec::new();
    while !limbs.is_empty() {
        let mut rem: u64 = 0;
        for l in limbs.iter_mut().rev() {
            let cur = (rem << 32) | *l as u64;
            *l = (cur / 1_000_000_000) as u32;
            rem = cur % 1_000_000_000;
        }
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        chunks.push(rem as u32);
    }
    let mut out = chunks.last().unwrap().to_string().into_bytes();
    for c in chunks.iter().rev().skip(1) {
        out.extend_from_slice(format!("{c:09}").as_bytes());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::le_bytes_to_decimal;

    #[test]
    fn nat_literals_convert_to_decimal() {
        let dec = |b: &[u8]| String::from_utf8(le_bytes_to_decimal(b)).unwrap();
        assert_eq!(dec(&[]), "0");
        assert_eq!(dec(&[0]), "0");
        assert_eq!(dec(&[7]), "7");
        assert_eq!(dec(&[0, 0, 0, 0, 1]), "4294967296");
        assert_eq!(dec(&[0x00, 0xca, 0x9a, 0x3b]), "1000000000");
        assert_eq!(dec(&[0xff; 8]), "18446744073709551615");
        // 2^200: several limbs, several base-10^9 digits.
        let mut p = vec![0u8; 26];
        p[25] = 1;
        assert_eq!(
            dec(&p),
            "1606938044258990275541962092341162602522202993782792835301376"
        );
    }
}
