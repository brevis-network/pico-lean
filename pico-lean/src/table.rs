//! The cutter's table for one proof: its units with what each costs to load and to check.
//!
//! Made from three things the host has after a profile run: the guest export of the unsplit
//! proof (as NDJSON, pruned to what the guest needs), the analysis of that export, and the
//! profile's rows. Untrusted, and an estimate throughout: the leaf precheck measures every leaf
//! the cutter plans.

use std::collections::HashMap;

use anyhow::{bail, ensure, Context, Result};
use serde_json::Value;

use crate::{
    cutter::{CostModel, Table, Terms, Unit},
    profile::Profile,
    stmt::{self, canon::Analysis, pubenv::PrivateUnit},
};

/// A table with the cost model fitted to the same profile.
pub struct Built {
    pub table: Table,
    pub model: CostModel,
    /// Position in [`Table::private`] of the unit that holds each private declaration name.
    /// For tests, which name the declarations they cut at.
    #[cfg_attr(not(test), allow(dead_code))]
    pub position_of: HashMap<String, usize>,
    /// The name keys of every unit's declarations, by the unit's index in [`Table::units`].
    pub keys: Vec<Vec<Vec<u8>>>,
}

/// Which of the export's three tables a record or a reference is in.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tab {
    Name = 0,
    Level = 1,
    Expr = 2,
}

/// A reference before the tables are joined: the table in the two high bits.
fn tagged(tab: Tab, id: u64) -> Result<u32> {
    ensure!(
        id < 1 << 30,
        "the export has too many records for the cost table"
    );
    Ok((tab as u32) << 30 | id as u32)
}

fn push_ref(out: &mut Vec<u32>, tab: Tab, x: Option<&Value>) -> Result<()> {
    if let Some(id) = x.and_then(Value::as_u64) {
        out.push(tagged(tab, id)?);
    }
    Ok(())
}

fn push_refs(out: &mut Vec<u32>, tab: Tab, xs: Option<&Value>) -> Result<()> {
    for x in xs.and_then(Value::as_array).into_iter().flatten() {
        push_ref(out, tab, Some(x))?;
    }
    Ok(())
}

/// What a name, level or expression record refers to. The same fields the statement crate's
/// pruner follows.
fn record_refs(v: &Value, out: &mut Vec<u32>) -> Result<()> {
    let Some(fields) = v.as_object() else {
        bail!("a record is not an object");
    };
    for (key, b) in fields {
        match key.as_str() {
            "str" | "num" => push_ref(out, Tab::Name, b.get("pre"))?,
            "succ" | "sort" => push_ref(out, Tab::Level, Some(b))?,
            "max" | "imax" => push_refs(out, Tab::Level, Some(b))?,
            "param" => push_ref(out, Tab::Name, Some(b))?,
            "const" => {
                push_ref(out, Tab::Name, b.get("name"))?;
                push_refs(out, Tab::Level, b.get("us"))?;
            }
            "app" => {
                push_ref(out, Tab::Expr, b.get("fn"))?;
                push_ref(out, Tab::Expr, b.get("arg"))?;
            }
            "lam" | "forallE" | "letE" => {
                push_ref(out, Tab::Name, b.get("name"))?;
                for field in ["type", "body", "value"] {
                    push_ref(out, Tab::Expr, b.get(field))?;
                }
            }
            "proj" => {
                push_ref(out, Tab::Name, b.get("typeName"))?;
                push_ref(out, Tab::Expr, b.get("struct"))?;
            }
            _ => {}
        }
    }
    Ok(())
}

/// What one declaration of a declaration record refers to, its value apart.
fn declaration_refs(b: &Value, out: &mut Vec<u32>) -> Result<()> {
    push_ref(out, Tab::Name, b.get("name"))?;
    push_ref(out, Tab::Name, b.get("induct"))?;
    push_ref(out, Tab::Expr, b.get("type"))?;
    for field in ["levelParams", "all", "ctors"] {
        push_refs(out, Tab::Name, b.get(field))?;
    }
    for rule in b
        .get("rules")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        push_ref(out, Tab::Name, rule.get("ctor"))?;
        push_ref(out, Tab::Expr, rule.get("rhs"))?;
    }
    Ok(())
}

const DECLARATION_TAGS: [&str; 6] = ["axiom", "def", "thm", "opaque", "quot", "inductive"];

/// One declaration record: how many declarations it holds, its bytes outside references, and
/// what a leaf loads with its interface and with its proof.
struct DeclarationRecord {
    declarations: u32,
    bytes: u32,
    iface: Vec<u32>,
    proof: Vec<u32>,
}

/// The index a tagged reference holds.
fn index_of(tagged: u32) -> u64 {
    u64::from(tagged & ((1 << 30) - 1))
}

/// The bytes the given references take in the export they were read from.
fn reference_bytes(refs: &[u32]) -> u32 {
    refs.iter().map(|&r| leb128_len(index_of(r))).sum()
}

fn declaration_record(v: &Value, bytes: u32) -> Result<Option<DeclarationRecord>> {
    let Some((tag, body)) = DECLARATION_TAGS
        .iter()
        .find_map(|t| v.get(*t).map(|b| (*t, b)))
    else {
        return Ok(None);
    };
    let mut record = DeclarationRecord {
        declarations: 1,
        bytes,
        iface: Vec::new(),
        proof: Vec::new(),
    };
    match tag {
        "inductive" => {
            record.declarations = 0;
            for field in ["types", "ctors", "recs"] {
                for member in body
                    .get(field)
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                {
                    record.declarations += 1;
                    declaration_refs(member, &mut record.iface)?;
                }
            }
        }
        // A leaf that does not establish a theorem loads it with its type as its value.
        "thm" => {
            declaration_refs(body, &mut record.iface)?;
            push_ref(&mut record.proof, Tab::Expr, body.get("value"))?;
        }
        _ => {
            declaration_refs(body, &mut record.iface)?;
            push_ref(&mut record.iface, Tab::Expr, body.get("value"))?;
        }
    }
    let referenced = reference_bytes(&record.iface) + reference_bytes(&record.proof);
    record.bytes = record.bytes.saturating_sub(referenced);
    Ok(Some(record))
}

fn leb128_len(mut n: u64) -> u32 {
    let mut len = 1;
    while n >= 0x80 {
        n >>= 7;
        len += 1;
    }
    len
}

/// About how many bytes a record takes in nanoda's binary form: a tag, then every number as
/// LEB128, every string with its length, every list with its count. The record's own index is
/// not written, and a nat literal is written as its magnitude. A reference to another record
/// is such a number, at the width of its index in this export: the table keeps a record's
/// size without its references, and the cutter prices them per leaf. The table scales the sum
/// of these to the real size of the binary export, so only the proportions matter.
fn binary_size(v: &Value) -> u32 {
    fn value(key: &str, v: &Value) -> u32 {
        match v {
            Value::Null => 0,
            Value::Bool(_) => 1,
            Value::Number(n) => leb128_len(n.as_u64().unwrap_or(u64::MAX)),
            // About 0.42 bytes a decimal digit.
            Value::String(s) if key == "natVal" => {
                let bytes = (s.len() as u32 * 27).div_ceil(64);
                leb128_len(u64::from(bytes)) + bytes
            }
            Value::String(s) => leb128_len(s.len() as u64) + s.len() as u32,
            Value::Array(a) => {
                leb128_len(a.len() as u64) + a.iter().map(|x| value(key, x)).sum::<u32>()
            }
            Value::Object(o) => o
                .iter()
                .filter(|(k, _)| !matches!(k.as_str(), "in" | "il" | "ie"))
                .map(|(k, x)| value(k, x))
                .sum(),
        }
    }
    1 + value("", v)
}

/// One table of records while the export is read: sizes, and tagged references.
#[derive(Default)]
struct Records {
    size: Vec<u32>,
    first: Vec<u32>,
    refs: Vec<u32>,
}

impl Records {
    fn add(&mut self, id: u64, size: u32, refs: &[u32]) -> Result<()> {
        ensure!(
            id as usize >= self.size.len(),
            "a record's index is used twice in the export"
        );
        // Index 0 of names and levels (the anonymous name, level zero) has no record.
        while self.size.len() < id as usize {
            self.size.push(0);
            self.first.push(self.refs.len() as u32);
        }
        self.size.push(size);
        self.first.push(self.refs.len() as u32);
        self.refs.extend_from_slice(refs);
        Ok(())
    }

    fn refs_of(&self, id: usize) -> &[u32] {
        let end = self
            .first
            .get(id + 1)
            .map_or(self.refs.len(), |&e| e as usize);
        &self.refs[self.first[id] as usize..end]
    }
}

/// The static graph and unit layout of `guest_export` that depend only on the export and its
/// [`Analysis`], ready to be built concurrently while `pico-lean __profile` runs in a child.
pub struct PreBuilt {
    unit_of: Vec<usize>,
    rank: Vec<u32>,
    units: Vec<Unit>,
    positions: Vec<u32>,
    position_of: HashMap<String, usize>,
    always: Vec<u32>,
    terms: Terms,
    header_bytes: u32,
    raw_total: u64,
    target: Option<(u32, Vec<u32>)>,
    keys: Vec<Vec<Vec<u8>>>,
}

enum ParsedTableLine {
    Table {
        tab: Tab,
        id: u64,
        size: u32,
        fixed: u32,
        refs: Vec<u32>,
    },
    Decl {
        size: u32,
        record: DeclarationRecord,
    },
}

impl PreBuilt {
    /// Build the static export graph reusing an existing [`Analysis`] and parallel line parsing.
    pub fn new(
        guest_export: &[u8],
        a: &Analysis,
        private: Vec<PrivateUnit>,
        target: &str,
    ) -> Result<Self> {
        use rayon::prelude::*;

        // Units in export order; the analysis lists inductive blocks first.
        let mut order: Vec<usize> = (0..a.units.len()).collect();
        order.sort_unstable_by_key(|&u| a.units[u].0);
        let mut rank = vec![0u32; a.units.len()];
        for (r, &u) in order.iter().enumerate() {
            rank[u] = r as u32;
        }
        let rank_of = |declaration: usize| rank[a.unit_of[declaration]];
        let mut units: Vec<Unit> = order
            .iter()
            .map(|&u| {
                let (s, e, _) = a.units[u];
                let deps = |lists: &[&Vec<Vec<Option<usize>>>]| -> Vec<u32> {
                    let mut out: Vec<u32> = lists
                        .iter()
                        .flat_map(|list| list[s..e].iter().flatten().flatten())
                        .map(|&d| rank_of(d))
                        .filter(|&d| d != rank[u])
                        .collect();
                    out.sort_unstable();
                    out.dedup();
                    out
                };
                Unit {
                    name: a.names[s].clone(),
                    declarations: (e - s) as u32,
                    iface_deps: deps(&[&a.type_deps, &a.meaning_deps]),
                    proof_deps: deps(&[&a.proof_deps]),
                    ..Unit::default()
                }
            })
            .collect();

        let lines: Vec<&[u8]> = guest_export
            .split(|&b| b == b'\n')
            .filter(|l| !l.is_empty())
            .collect();
        let header_bytes = match lines.first() {
            Some(&meta) => {
                let v: Value =
                    serde_json::from_slice(meta).context("line 1 of the guest export")?;
                binary_size(&v)
            }
            None => 0,
        };
        let mut raw_total = u64::from(header_bytes);

        let body = if lines.is_empty() {
            &[][..]
        } else {
            &lines[1..]
        };
        let parse_line = |(idx, &line): (usize, &&[u8])| -> Result<ParsedTableLine> {
            let number = idx + 1;
            let v: Value = serde_json::from_slice(line)
                .with_context(|| format!("line {} of the guest export", number + 1))?;
            let size = binary_size(&v);
            let id = [("in", Tab::Name), ("il", Tab::Level), ("ie", Tab::Expr)]
                .into_iter()
                .find_map(|(key, tab)| Some((tab, v.get(key)?.as_u64()?)));
            if let Some((tab, id)) = id {
                let mut refs = Vec::new();
                record_refs(&v, &mut refs)?;
                let fixed = size.saturating_sub(reference_bytes(&refs));
                return Ok(ParsedTableLine::Table {
                    tab,
                    id,
                    size,
                    fixed,
                    refs,
                });
            }
            let record = declaration_record(&v, size)?
                .with_context(|| format!("line {} of the guest export is no record", number + 1))?;
            Ok(ParsedTableLine::Decl { size, record })
        };

        let parsed_lines: Vec<Result<ParsedTableLine>> = if body.len() >= 4096 {
            body.par_iter().enumerate().map(parse_line).collect()
        } else {
            body.iter().enumerate().map(parse_line).collect()
        };

        let mut tables: [Records; 3] = Default::default();
        let mut next_unit = 0;
        for item in parsed_lines {
            match item? {
                ParsedTableLine::Table {
                    tab,
                    id,
                    size,
                    fixed,
                    refs,
                } => {
                    raw_total += u64::from(size);
                    tables[tab as usize].add(id, fixed, &refs)?;
                }
                ParsedTableLine::Decl { size, record } => {
                    raw_total += u64::from(size);
                    let unit = units
                        .get_mut(next_unit)
                        .context("the export has more declaration records than units")?;
                    ensure!(
                        unit.declarations == record.declarations,
                        "the declaration records of the export do not line up with its units"
                    );
                    unit.record_bytes = record.bytes;
                    unit.iface_roots = record.iface;
                    unit.proof_roots = record.proof;
                    next_unit += 1;
                }
            }
        }
        ensure!(
            next_unit == units.len(),
            "the export has fewer declaration records than units"
        );

        // Join the three tables into one graph.
        let offset = [
            0,
            tables[0].size.len() as u32,
            (tables[0].size.len() + tables[1].size.len()) as u32,
        ];
        let node = |tagged: u32| -> Result<u32> {
            let (tab, id) = ((tagged >> 30) as usize, tagged & ((1 << 30) - 1));
            ensure!(
                (id as usize) < tables[tab].size.len(),
                "the export refers to a record it does not have"
            );
            Ok(offset[tab] + id)
        };
        let mut terms = Terms::default();
        terms.tables(offset[1], offset[2]);
        let mut refs = Vec::new();
        for table in &tables {
            for id in 0..table.size.len() {
                refs.clear();
                for &r in table.refs_of(id) {
                    refs.push(node(r)?);
                }
                terms.push(table.size[id], &refs);
            }
        }
        for unit in &mut units {
            for root in unit.iface_roots.iter_mut().chain(&mut unit.proof_roots) {
                *root = node(*root)?;
            }
        }

        // The units the target's statement reaches: its type's, then theirs through types and
        // values, as the statement digest walks them.
        let target = a.find_key(&stmt::name_key_of_str(target)).map(|t| {
            let mut reached = vec![false; a.units.len()];
            let mut todo: Vec<usize> = a.type_deps[t].iter().flatten().copied().collect();
            while let Some(d) = todo.pop() {
                let u = a.unit_of[d];
                if d == t || std::mem::replace(&mut reached[u], true) {
                    continue;
                }
                let (s, e, _) = a.units[u];
                for m in s..e {
                    todo.extend(a.type_deps[m].iter().chain(&a.meaning_deps[m]).flatten());
                }
            }
            let own = rank_of(t);
            let statement: Vec<u32> = (0..a.units.len())
                .filter(|&u| reached[u] && rank[u] != own)
                .map(|u| rank[u])
                .collect();
            (own, statement)
        });
        let keys: Vec<Vec<Vec<u8>>> = order
            .iter()
            .map(|&u| a.keys[a.units[u].0..a.units[u].1].to_vec())
            .collect();

        // The private units in checked order, as the statement crate's pruner numbers them.
        let mut positions = Vec::new();
        let mut position_of = HashMap::new();
        for (position, unit) in private.into_iter().enumerate() {
            let first = unit.keys.first().context("a private unit without a name")?;
            let declaration = a
                .find_key(first)
                .context("a private unit is not in the export")?;
            positions.push(rank_of(declaration));
            for name in unit.names {
                position_of.insert(name, position);
            }
        }
        let always = stmt::KERNEL_NAMES
            .iter()
            .filter_map(|k| a.find_key(&stmt::name_key_of_str(k)))
            .map(rank_of)
            .collect();

        Ok(Self {
            unit_of: a.unit_of.clone(),
            rank,
            units,
            positions,
            position_of,
            always,
            terms,
            header_bytes,
            raw_total,
            target,
            keys,
        })
    }

    /// Fold the measurements and lookups from `profile` into this pre-built graph.
    pub fn finish(mut self, binary_len: u64, profile: &Profile, by_lookups: bool) -> Result<Built> {
        let rank_of = |declaration: usize| self.rank[self.unit_of[declaration]];
        ensure!(
            profile.lookups.is_empty() || profile.lookups.len() == profile.rows.len(),
            "the profile's lookups do not line up with its rows"
        );
        for (k, row) in profile.rows.iter().enumerate() {
            let declaration = row.index as usize;
            ensure!(
                declaration < self.unit_of.len(),
                "the profile has a row for a declaration the export does not have"
            );
            let own = rank_of(declaration);
            let unit = &mut self.units[own as usize];
            unit.check_bytes += row.bytes;
            unit.check_requests += row.requests;
            unit.check_steps += row.eval_steps;
            unit.check_live = unit
                .check_live
                .max(row.live_peak.saturating_sub(row.live_before));
            unit.stack = unit.stack.max(row.stack);
            for &found in profile.lookups.get(k).into_iter().flatten() {
                ensure!(
                    (found as usize) < self.unit_of.len(),
                    "the profile has a lookup of a declaration the export does not have"
                );
                unit.lookups.push(rank_of(found as usize));
            }
            unit.lookups.sort_unstable();
            unit.lookups.dedup();
            unit.lookups.retain(|&u| u != own);
        }

        let table = Table {
            units: self.units,
            private: self.positions,
            always: self.always,
            terms: self.terms,
            header_bytes: self.header_bytes,
            byte_scale: binary_len as f64 / self.raw_total.max(1) as f64,
            by_lookups: by_lookups && !profile.lookups.is_empty(),
            target: self.target,
        };
        let has_unstepped_checks = !profile.rows.is_empty()
            && profile.rows.iter().all(|r| r.eval_steps == 0)
            && profile.rows.iter().any(|r| r.bytes > 0);
        let model = if has_unstepped_checks {
            CostModel::without_eval_steps()
        } else {
            CostModel::default()
        };
        Ok(Built {
            table,
            model,
            position_of: self.position_of,
            keys: self.keys,
        })
    }
}

/// Build the table of `guest_export` (NDJSON, as the pruner wrote it for the unsplit guest),
/// whose binary form has `binary_len` bytes, from the rows of its profile run. `private` are
/// its private units in checked order (`pubenv::private_units`), the numbering the pruner cuts
/// leaves by. `target` is the theorem to prove. With `by_lookups`, leaves are filled with what
/// the profile saw their checks look up.
pub fn build(
    guest_export: &[u8],
    binary_len: u64,
    private: Vec<PrivateUnit>,
    profile: &Profile,
    target: &str,
    by_lookups: bool,
) -> Result<Built> {
    let a = Analysis::new(&stmt::parse_export(guest_export)?)?;
    PreBuilt::new(guest_export, &a, private, target)?.finish(binary_len, profile, by_lookups)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leb128_lengths() {
        assert_eq!(
            [0, 127, 128, 16383, 16384, u64::MAX].map(leb128_len),
            [1, 1, 2, 2, 3, 10]
        );
    }

    #[test]
    fn the_size_of_a_record_leaves_out_keys_and_its_own_index() {
        let app: Value = serde_json::from_str(r#"{"ie":70000,"app":{"fn":300,"arg":5}}"#).unwrap();
        // Tag, a two-byte and a one-byte reference; the index 70000 is not written.
        assert_eq!(binary_size(&app), 1 + 2 + 1);
        let name: Value =
            serde_json::from_str(r#"{"in":7,"str":{"pre":1,"str":"hello"}}"#).unwrap();
        assert_eq!(binary_size(&name), 1 + 1 + 1 + 5);
        let nat: Value = serde_json::from_str(r#"{"ie":1,"natVal":"1234567890"}"#).unwrap();
        // Ten digits are five bytes of magnitude.
        assert_eq!(binary_size(&nat), 1 + 1 + 5);
    }

    #[test]
    fn a_theorem_record_splits_into_interface_and_proof() {
        let thm: Value = serde_json::from_str(
            r#"{"thm":{"name":4,"levelParams":[2,3],"type":10,"value":11,"all":[4]}}"#,
        )
        .unwrap();
        let r = declaration_record(&thm, 9).unwrap().unwrap();
        let n = |id| tagged(Tab::Name, id).unwrap();
        let e = |id| tagged(Tab::Expr, id).unwrap();
        assert_eq!(r.declarations, 1);
        assert_eq!(r.iface, [n(4), e(10), n(2), n(3), n(4)]);
        assert_eq!(r.proof, [e(11)]);
        // Its size is kept without its six references, one byte each at these indices.
        assert_eq!(r.bytes, 9 - 6);
        assert_eq!(
            reference_bytes(&[n(4), e(127), e(128), e(70_000)]),
            1 + 1 + 2 + 3
        );
        // A definition's value is part of its interface.
        let def: Value =
            serde_json::from_str(r#"{"def":{"name":4,"levelParams":[],"type":10,"value":11}}"#)
                .unwrap();
        let r = declaration_record(&def, 9).unwrap().unwrap();
        assert_eq!(r.iface, [n(4), e(10), e(11)]);
        assert!(r.proof.is_empty());
        // An inductive record holds one declaration per type, constructor and recursor.
        let ind: Value = serde_json::from_str(
            r#"{"inductive":{"types":[{"name":1,"type":2,"all":[1],"ctors":[3]}],
                "ctors":[{"name":3,"induct":1,"type":4}],
                "recs":[{"name":5,"type":6,"all":[1],"rules":[{"ctor":3,"rhs":7}]}]}}"#,
        )
        .unwrap();
        let r = declaration_record(&ind, 9).unwrap().unwrap();
        assert_eq!(r.declarations, 3);
        assert!(r.proof.is_empty());
        assert!(r.iface.contains(&e(7)) && r.iface.contains(&n(5)));
        assert!(declaration_record(&serde_json::json!({"ie": 1}), 1)
            .unwrap()
            .is_none());
    }

    #[test]
    fn records_keep_their_references_and_refuse_an_index_twice() {
        let mut r = Records::default();
        r.add(1, 5, &[7]).unwrap();
        r.add(3, 6, &[8, 9]).unwrap();
        assert_eq!(r.size, [0, 5, 0, 6]);
        assert_eq!(r.refs_of(0), [] as [u32; 0]);
        assert_eq!(r.refs_of(1), [7]);
        assert_eq!(r.refs_of(2), [] as [u32; 0]);
        assert_eq!(r.refs_of(3), [8, 9]);
        assert!(r.add(3, 1, &[]).is_err());
        assert!(tagged(Tab::Expr, 1 << 30).is_err());
    }
}
