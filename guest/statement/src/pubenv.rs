//! The public environment (host side): building the Merkle tree from a full export, and pruning a
//! prover's full-closure export down to what the guest needs.
//!
//! Every member name of a unit ([`Analysis`]) is a leaf carrying the unit digest and `axioms_ok`
//! (whitelisted axioms only, transitively, proofs included). Unclean leaves stay in the tree so
//! their names cannot be redefined privately, but the guest never loads them; unsafe and partial
//! records never enter.
//!
//! The guest-side checks are [`verify_membership`] / [`verify_non_membership`] (sha2 only).

use std::collections::{HashMap, HashSet};

use serde_json::Value;

pub use crate::merkle::{
    verify_membership, verify_non_membership, EnvLeaf, MembershipProof, NeighborProof,
    NonMembershipProof, PublicEnvTree,
};
use crate::{
    canon::{name_key_of_str, parse_export, strip_unsafe, whitelist_of, Analysis, Kind},
    checker::build_leaf_witness,
    AxiomSpec, Error, LeafWitness, PublicWitness, DEFAULT_AXIOMS, KERNEL_NAMES, NEVER_ADMITTED,
};

// ---------------------------------------------------------------------------------------------
// Building the tree.

#[derive(Debug, Clone, Default)]
pub struct BuildStats {
    pub unsafe_records_dropped: usize,
    /// Units whose closure leaves the whitelist: (member names, offending axioms / missing names).
    pub unclean_units: Vec<(Vec<String>, Vec<String>)>,
    /// Kernel-special names that are absent or unclean.
    pub missing_kernel_names: Vec<String>,
}

pub struct PublicEnv {
    pub tree: PublicEnvTree,
    pub whitelist: Vec<AxiomSpec>,
    pub stats: BuildStats,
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
            let present: Vec<&str> = DEFAULT_AXIOMS
                .iter()
                .copied()
                .filter(|n| a.find_key(&name_key_of_str(n)).is_some())
                .collect();
            whitelist_of(&a, &present)?
        }
    };
    let clean = a.axiom_clean_units(&whitelist);
    let mut stats = BuildStats {
        unsafe_records_dropped,
        ..Default::default()
    };
    let mut leaves = Vec::with_capacity(a.keys.len());
    for (u, &(s, e, digest)) in a.units.iter().enumerate() {
        if !clean[u] {
            stats
                .unclean_units
                .push((a.names[s..e].to_vec(), bad_roots(&a, &whitelist, u)));
        }
        for i in s..e {
            leaves.push(EnvLeaf {
                name: a.names[i].clone(),
                key: a.keys[i].clone(),
                digest,
                axioms_ok: clean[u],
            });
        }
    }
    for k in KERNEL_NAMES {
        if !a
            .find_key(&name_key_of_str(k))
            .is_some_and(|i| clean[a.unit_of[i]])
        {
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
    Ok(PublicEnv {
        tree,
        whitelist,
        stats,
    })
}

fn unit_deps(a: &Analysis, u: usize, with_proofs: bool) -> (Vec<usize>, bool) {
    let (s, e, _) = a.units[u];
    let mut out = Vec::new();
    let mut missing = false;
    for m in s..e {
        let proofs: &[Option<usize>] = if with_proofs { &a.proof_deps[m] } else { &[] };
        for d in a.type_deps[m]
            .iter()
            .chain(&a.meaning_deps[m])
            .chain(proofs)
        {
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
    let allowed: HashSet<_> = whitelist
        .iter()
        .filter(|w| w.name != NEVER_ADMITTED)
        .map(|w| w.digest)
        .collect();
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
            out.push(format!(
                "<missing constant, referenced from {}>",
                a.names[s]
            ));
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

pub struct Pruned {
    pub export: Vec<u8>,
    pub witness: PublicWitness,
}

/// Keep every private unit with everything checking it needs; of the public units keep only what
/// stating them needs (types, definition values, inductive structure). A kept public theorem's
/// value is replaced by its own type: a placeholder, since the guest loads public theorems as
/// axioms of their type. Kernel-special names present in the export are kept. Names, levels and
/// expressions are renumbered densely in original order. The witness has one entry per member
/// name of every kept unit.
pub fn prune_for_guest(full_closure_export: &[u8], tree: &PublicEnvTree) -> Result<Pruned, Error> {
    if crate::canon::has_unsafe_marker(full_closure_export) {
        return Err(Error::Policy(
            "export has unsafe/partial declarations".into(),
        ));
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
                    let why = if l.digest != digest {
                        "differs from the published unit"
                    } else {
                        "is published as not axiom-clean"
                    };
                    return Err(Error::Policy(format!(
                        "{} is a public name but this export's unit {why}",
                        a.names[i]
                    )));
                }
                hits += 1;
            }
        }
        if hits == e - s {
            public[u] = true;
        } else if hits != 0 {
            return Err(Error::Policy(format!(
                "unit {:?} is partly public",
                &a.names[s..e]
            )));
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
            return Err(Error::Policy(format!(
                "{} refers to a constant missing from the export",
                a.names[a.units[u].0]
            )));
        }
        stack.extend(deps.into_iter().filter(|&d| !keep[d]));
    }

    let mut witness = PublicWitness {
        leaf_count: tree.len(),
        ..Default::default()
    };
    let mut keep_key: HashMap<Vec<u8>, bool> = HashMap::new();
    for u in (0..n).filter(|&u| keep[u]) {
        let (s, e, _) = a.units[u];
        for i in s..e {
            let key = &a.keys[i];
            if public[u] {
                witness.public.push((
                    key.clone(),
                    tree.membership(key).expect("public key is in the tree"),
                ));
            } else {
                let p = tree.non_membership(key).ok_or_else(|| {
                    Error::Witness(format!(
                        "private declaration {} reuses a public name",
                        a.names[i]
                    ))
                })?;
                witness.private.push((key.clone(), p));
            }
            keep_key.insert(key.clone(), public[u]);
        }
    }
    drop(a);

    let export = rewrite(full_closure_export, &keep_key)?;
    Ok(Pruned { export, witness })
}

// ---------------------------------------------------------------------------------------------
// Pruning for one leaf of a proof that is proved in several parts (untrusted host code; the
// leaf re-verifies its export, and the aggregator ties the leaves together). A reference for
// the tests and for the host: it cuts where it is told to, and knows nothing of costs.

/// One private unit of an export: a declaration, or an inductive block with all its members.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrivateUnit {
    /// The names of its declarations, in export order.
    pub names: Vec<String>,
    pub keys: Vec<Vec<u8>>,
}

/// Which units of an analysed export are public as the guest will see them (every name in the
/// tree with this unit's digest and a clean axiom closure), and the private ones in checked
/// order, which is export order.
fn split_units(a: &Analysis, tree: &PublicEnvTree) -> (Vec<bool>, Vec<usize>) {
    let public: Vec<bool> = a
        .units
        .iter()
        .map(|&(s, e, digest)| {
            (s..e).all(|i| {
                tree.get(&a.keys[i])
                    .is_some_and(|l| l.digest == digest && l.axioms_ok)
            })
        })
        .collect();
    let mut private: Vec<usize> = (0..a.units.len()).filter(|&u| !public[u]).collect();
    private.sort_by_key(|&u| a.units[u].0);
    (public, private)
}

/// The private units of an export, in the order the guest checks them. A proof may be cut
/// between any two of them: a leaf establishes a range of this list.
pub fn private_units(export: &[u8], tree: &PublicEnvTree) -> Result<Vec<PrivateUnit>, Error> {
    let a = Analysis::new(&parse_export(export)?)?;
    let (_, private) = split_units(&a, tree);
    Ok(private
        .into_iter()
        .map(|u| {
            let (s, e, _) = a.units[u];
            PrivateUnit {
                names: a.names[s..e].to_vec(),
                keys: a.keys[s..e].to_vec(),
            }
        })
        .collect())
}

pub struct LeafPruned {
    pub export: Vec<u8>,
    pub witness: LeafWitness,
}

/// The export and witness of the leaf that establishes the private units `units` (a range of
/// [`private_units`]) of `export`, which is a guest export as [`prune_for_guest`] writes it.
///
/// The units of the range are kept whole. Of everything they reach, only what stating it needs
/// is kept, as [`prune_for_guest`] does for public units: an earlier private unit becomes an
/// assumed one, present through its interface, and a kept theorem that is not established here
/// has its value replaced by its type. A unit of the range that needs a later private unit is
/// an error of the export.
pub fn prune_for_leaf(
    export: &[u8],
    tree: &PublicEnvTree,
    units: std::ops::Range<usize>,
) -> Result<LeafPruned, Error> {
    prune_leaf(export, tree, units, None)
}

/// [`prune_for_leaf`], keeping of what the range's units reach only the units that have a name
/// key in `wanted`, and the units that hold a kernel-special name ([`KERNEL_NAMES`]), which stay
/// whatever `wanted` says. A dropped private unit is not assumed by the leaf: it is in neither
/// its export nor its witness, so not in its assumed list.
///
/// Which declarations a leaf is given is the prover's choice of input, as the whole export is.
/// The choice cannot make a false statement accepted: the guest binds every declaration it is
/// given (a Merkle proof, the assumed list, or its own check) whatever else is absent, and a
/// declaration that is absent is at most a constant the checker never opens, so what checks
/// without it holds whatever its value. The choice can change which proofs are accepted, but
/// only for inputs this tool does not write: a leaf that lacks a definition some check would
/// unfold can pass where the whole environment makes the checker refuse.
///
/// What makes the tool's own leaves agree with the single run are two things a check depends
/// on, both the same in the leaf as in the unsplit run:
///
/// - *The declarations it looks up.* The tool passes as `wanted` every declaration that each
///   check of the leaf looked up in the unsplit run ([`lookup`]). A check finds in the leaf
///   every declaration it found there, and none it did not.
/// - *The special names the export holds.* The checker reads literals and reduces arithmetic
///   through a fixed set of names (`KERNEL_NAMES`), which it takes from the export's table of
///   names without looking anything up: `""` is `String.ofList []` only while `Char.ofNat` and
///   `List.cons` are names of the export, used or not. The unsplit export holds every such
///   declaration the proof's export has ([`prune_for_guest`]), and so does every leaf, by the
///   rule above. Not covered: a special name that the unsplit export holds only inside other
///   names or terms, with no declaration. A public environment that `pico-lean env-root`
///   accepts declares them all ([`build_public_env_with`], `strict`).
///
/// A check that starts from the same two performs the same computation and ends the same way.
/// Nothing the guest accepts depends on how the host arrived at `wanted`.
pub fn prune_for_leaf_keeping(
    export: &[u8],
    tree: &PublicEnvTree,
    units: std::ops::Range<usize>,
    wanted: &HashSet<Vec<u8>>,
) -> Result<LeafPruned, Error> {
    prune_leaf(export, tree, units, Some(wanted))
}

/// The recorder of the checker's environment lookups, for a profile run on the host.
pub use nanoda_lib::lookup;

enum SlicerLine {
    Table {
        tab: Tab,
        id: u64,
        val: Value,
    },
    Decl {
        unit: Option<usize>,
        full: Value,
        full_refs: Vec<(Tab, u64)>,
        stub: Option<(Value, Vec<(Tab, u64)>)>,
    },
}

/// The references one line of the export makes, each a table and an id in it.
type Refs = Vec<(Tab, u64)>;

/// Pre-indexed guest export for cutting many leaves of one `--split` proof without re-parsing
/// `guest_export`, re-running [`Analysis::new`], or re-parsing each rewritten leaf in
/// [`build_leaf_witness`] on every leaf.
pub struct LeafSlicer<'a> {
    tree: &'a PublicEnvTree,
    a: Analysis,
    public: Vec<bool>,
    private: Vec<usize>,
    rank: Vec<usize>,
    kernel_units: Vec<usize>,
    deps_no_proof: Vec<(Vec<usize>, bool)>,
    deps_with_proof: Vec<(Vec<usize>, bool)>,
    meta_line: Vec<u8>,
    lines: Vec<SlicerLine>,
    dense_refs: Option<[Vec<Refs>; 3]>,
    sparse_refs: [HashMap<u64, Refs>; 3],
}

impl<'a> LeafSlicer<'a> {
    /// Parse and index `guest_export` once for repeated [`Self::prune_leaf`] calls.
    pub fn new(guest_export: &'a [u8], tree: &'a PublicEnvTree) -> Result<Self, Error> {
        let ef = parse_export(guest_export)?;
        let a = Analysis::new(&ef)?;
        drop(ef);

        let (public, private) = split_units(&a, tree);
        let n = a.units.len();
        let mut rank = vec![usize::MAX; n];
        for (r, &u) in private.iter().enumerate() {
            rank[u] = r;
        }
        let mut kernel_units = Vec::new();
        for k in KERNEL_NAMES {
            if let Some(i) = a.find_key(&name_key_of_str(k)) {
                kernel_units.push(a.unit_of[i]);
            }
        }
        let deps_no_proof: Vec<(Vec<usize>, bool)> =
            (0..n).map(|u| unit_deps(&a, u, false)).collect();
        let deps_with_proof: Vec<(Vec<usize>, bool)> =
            (0..n).map(|u| unit_deps(&a, u, true)).collect();

        let mut key_to_unit: HashMap<&[u8], usize> = HashMap::with_capacity(a.keys.len());
        for (i, k) in a.keys.iter().enumerate() {
            key_to_unit.insert(k.as_slice(), a.unit_of[i]);
        }

        let raw_lines: Vec<&[u8]> = guest_export
            .split(|&b| b == b'\n')
            .filter(|l| !l.is_empty())
            .collect();
        let meta_line = raw_lines
            .first()
            .ok_or_else(|| Error::Parse("empty export".into()))?
            .to_vec();

        let mut names: HashMap<u64, (u64, NamePart)> = HashMap::new();
        let mut sparse_refs: [HashMap<u64, Vec<(Tab, u64)>>; 3] = Default::default();
        let mut max_id = [0u64; 3];
        let mut lines = Vec::with_capacity(raw_lines.len().saturating_sub(1));

        for (li, &line) in raw_lines.iter().enumerate().skip(1) {
            let v: Value = serde_json::from_slice(line).map_err(|e| Error::Parse(e.to_string()))?;
            if is_decl_line(line) {
                let first = decl_member_name_ids(&v).first().copied().unwrap_or(0);
                let key = json_key(&names, first);
                let unit = key_to_unit.get(key.as_slice()).copied();
                let mut full_refs = Vec::new();
                let stub = if unit.is_some() {
                    refs_of(&v, &mut full_refs);
                    if v.get("thm").is_some() {
                        let mut sv = v.clone();
                        if let Some(b) = sv.get_mut("thm") {
                            let ty = b.get("type").cloned().unwrap_or(Value::Null);
                            b["value"] = ty;
                        }
                        let mut sr = Vec::new();
                        refs_of(&sv, &mut sr);
                        Some((sv, sr))
                    } else {
                        None
                    }
                } else {
                    None
                };
                lines.push(SlicerLine::Decl {
                    unit,
                    full: v,
                    full_refs,
                    stub,
                });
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
            let ti = t as usize;
            max_id[ti] = max_id[ti].max(id);
            sparse_refs[ti].insert(id, r);
            lines.push(SlicerLine::Table { tab: t, id, val: v });
        }

        let cap_bound = (raw_lines.len() as u64)
            .saturating_mul(4)
            .saturating_add(64);
        let is_dense = max_id.iter().all(|&m| m <= cap_bound);
        let dense_refs = if is_dense {
            let mut dense: [Vec<Vec<(Tab, u64)>>; 3] = Default::default();
            for ti in 0..3 {
                dense[ti].resize_with(max_id[ti] as usize + 1, Vec::new);
                for (id, r) in std::mem::take(&mut sparse_refs[ti]) {
                    dense[ti][id as usize] = r;
                }
            }
            Some(dense)
        } else {
            None
        };

        Ok(Self {
            tree,
            a,
            public,
            private,
            rank,
            kernel_units,
            deps_no_proof,
            deps_with_proof,
            meta_line,
            lines,
            dense_refs,
            sparse_refs,
        })
    }

    /// Build the [`LeafPruned`] export and witness for `units` (with optional `wanted` filter),
    /// producing byte-for-byte identical output to [`prune_for_leaf`] /
    /// [`prune_for_leaf_keeping`].
    pub fn prune_leaf(
        &self,
        units: std::ops::Range<usize>,
        wanted: Option<&HashSet<Vec<u8>>>,
    ) -> Result<LeafPruned, Error> {
        if units.start > units.end || units.end > self.private.len() {
            return Err(Error::Policy(format!(
                "no private units {units:?}: the export has {}",
                self.private.len()
            )));
        }
        let n = self.a.units.len();
        let established = |u: usize| !self.public[u] && units.contains(&self.rank[u]);

        let mut keep = vec![false; n];
        let mut stack: Vec<usize> = self.private[units.clone()].to_vec();
        stack.extend_from_slice(&self.kernel_units);
        while let Some(u) = stack.pop() {
            if keep[u] {
                continue;
            }
            if !self.public[u] && self.rank[u] >= units.end {
                return Err(Error::Policy(format!(
                    "{} is needed before the leaf that establishes it",
                    self.a.names[self.a.units[u].0]
                )));
            }
            keep[u] = true;
            let (deps, missing) = if established(u) {
                &self.deps_with_proof[u]
            } else {
                &self.deps_no_proof[u]
            };
            if *missing {
                return Err(Error::Policy(format!(
                    "{} refers to a constant missing from the export",
                    self.a.names[self.a.units[u].0]
                )));
            }
            stack.extend(deps.iter().copied().filter(|&d| !keep[d]));
        }

        if let Some(wanted) = wanted {
            for u in 0..n {
                if keep[u] && !established(u) && !self.kernel_units.contains(&u) {
                    let (s, e, _) = self.a.units[u];
                    keep[u] = self.a.keys[s..e].iter().any(|k| wanted.contains(k));
                }
            }
        }

        let mut ref_stack: Vec<(Tab, u64)> = Vec::new();
        for item in &self.lines {
            if let SlicerLine::Decl {
                unit: Some(u),
                full_refs,
                stub,
                ..
            } = item
            {
                if keep[*u] {
                    if !established(*u) {
                        if let Some((_, sr)) = stub {
                            ref_stack.extend_from_slice(sr);
                        } else {
                            ref_stack.extend_from_slice(full_refs);
                        }
                    } else {
                        ref_stack.extend_from_slice(full_refs);
                    }
                }
            }
        }

        let mut out = Vec::new();
        out.extend_from_slice(&self.meta_line);
        out.push(b'\n');

        if let Some(dense) = &self.dense_refs {
            let mut live_bits: [Vec<bool>; 3] = [
                vec![false; dense[0].len()],
                vec![false; dense[1].len()],
                vec![false; dense[2].len()],
            ];
            let mut live_ids: [Vec<u64>; 3] = Default::default();
            while let Some((t, id)) = ref_stack.pop() {
                if t != Tab::Expr && id == 0 {
                    continue;
                }
                let ti = t as usize;
                let idx = id as usize;
                if idx >= live_bits[ti].len() || live_bits[ti][idx] {
                    continue;
                }
                live_bits[ti][idx] = true;
                live_ids[ti].push(id);
                ref_stack.extend_from_slice(&dense[ti][idx]);
            }
            let mut remap: [Vec<u64>; 3] = [
                vec![0; dense[0].len()],
                vec![0; dense[1].len()],
                vec![0; dense[2].len()],
            ];
            for t in [Tab::Name, Tab::Level, Tab::Expr] {
                let ti = t as usize;
                live_ids[ti].sort_unstable();
                let base = if t == Tab::Expr { 0 } else { 1 };
                for (k, &id) in live_ids[ti].iter().enumerate() {
                    remap[ti][id as usize] = k as u64 + base;
                }
            }
            let map = |t: Tab, i: u64| -> u64 { remap[t as usize][i as usize] };
            for item in &self.lines {
                match item {
                    SlicerLine::Decl {
                        unit: Some(u),
                        full,
                        stub,
                        ..
                    } if keep[*u] => {
                        let mut v = if !established(*u) {
                            if let Some((sv, _)) = stub {
                                sv.clone()
                            } else {
                                full.clone()
                            }
                        } else {
                            full.clone()
                        };
                        remap_refs(&mut v, &map);
                        serde_json::to_writer(&mut out, &v)
                            .map_err(|e| Error::Encoding(e.to_string()))?;
                        out.push(b'\n');
                    }
                    SlicerLine::Decl { .. } => {}
                    SlicerLine::Table { tab, id, val } => {
                        let ti = *tab as usize;
                        let idx = *id as usize;
                        if idx >= live_bits[ti].len() || !live_bits[ti][idx] {
                            continue;
                        }
                        let mut v = val.clone();
                        remap_refs(&mut v, &map);
                        serde_json::to_writer(&mut out, &v)
                            .map_err(|e| Error::Encoding(e.to_string()))?;
                        out.push(b'\n');
                    }
                }
            }
        } else {
            let mut live: [HashSet<u64>; 3] = Default::default();
            while let Some((t, id)) = ref_stack.pop() {
                if (t != Tab::Expr && id == 0) || !live[t as usize].insert(id) {
                    continue;
                }
                if let Some(r) = self.sparse_refs[t as usize].get(&id) {
                    ref_stack.extend_from_slice(r);
                }
            }
            let mut maps: [HashMap<u64, u64>; 3] = Default::default();
            for t in [Tab::Name, Tab::Level, Tab::Expr] {
                let ti = t as usize;
                let mut ids: Vec<u64> = live[ti].iter().copied().collect();
                ids.sort_unstable();
                let base = if t == Tab::Expr { 0 } else { 1 };
                if t != Tab::Expr {
                    maps[ti].insert(0, 0);
                }
                for (k, id) in ids.into_iter().enumerate() {
                    maps[ti].insert(id, k as u64 + base);
                }
            }
            let map = |t: Tab, i: u64| -> u64 {
                *maps[t as usize]
                    .get(&i)
                    .expect("reference to a live record")
            };
            for item in &self.lines {
                match item {
                    SlicerLine::Decl {
                        unit: Some(u),
                        full,
                        stub,
                        ..
                    } if keep[*u] => {
                        let mut v = if !established(*u) {
                            if let Some((sv, _)) = stub {
                                sv.clone()
                            } else {
                                full.clone()
                            }
                        } else {
                            full.clone()
                        };
                        remap_refs(&mut v, &map);
                        serde_json::to_writer(&mut out, &v)
                            .map_err(|e| Error::Encoding(e.to_string()))?;
                        out.push(b'\n');
                    }
                    SlicerLine::Decl { .. } => {}
                    SlicerLine::Table { tab, id, val } => {
                        if !live[*tab as usize].contains(id) {
                            continue;
                        }
                        let mut v = val.clone();
                        remap_refs(&mut v, &map);
                        serde_json::to_writer(&mut out, &v)
                            .map_err(|e| Error::Encoding(e.to_string()))?;
                        out.push(b'\n');
                    }
                }
            }
        }

        let mut witness = LeafWitness {
            leaf_count: self.tree.len(),
            ..Default::default()
        };
        for u in (0..n).filter(|&u| keep[u]) {
            let (s, e, _) = self.a.units[u];
            let is_pub = self.public[u];
            let is_est = established(u);
            for i in s..e {
                let k = &self.a.keys[i];
                if is_pub {
                    witness
                        .public
                        .push((k.clone(), self.tree.membership(k).unwrap()));
                } else if !is_est {
                    witness.assumed.push(k.clone());
                } else {
                    let p = self.tree.non_membership(k).ok_or_else(|| {
                        Error::Witness(format!(
                            "private declaration {} reuses a public name",
                            self.a.names[i]
                        ))
                    })?;
                    witness.established.push((k.clone(), p));
                }
            }
        }

        Ok(LeafPruned {
            export: out,
            witness,
        })
    }
}

fn prune_leaf(
    export: &[u8],
    tree: &PublicEnvTree,
    units: std::ops::Range<usize>,
    wanted: Option<&HashSet<Vec<u8>>>,
) -> Result<LeafPruned, Error> {
    let a = Analysis::new(&parse_export(export)?)?;
    let (public, private) = split_units(&a, tree);
    if units.start > units.end || units.end > private.len() {
        return Err(Error::Policy(format!(
            "no private units {units:?}: the export has {}",
            private.len()
        )));
    }
    let n = a.units.len();
    let mut rank = vec![usize::MAX; n];
    for (r, &u) in private.iter().enumerate() {
        rank[u] = r;
    }
    let established = |u: usize| !public[u] && units.contains(&rank[u]);

    let mut keep = vec![false; n];
    let mut stack: Vec<usize> = private[units.clone()].to_vec();
    for k in KERNEL_NAMES {
        if let Some(i) = a.find_key(&name_key_of_str(k)) {
            stack.push(a.unit_of[i]);
        }
    }
    while let Some(u) = stack.pop() {
        if keep[u] {
            continue;
        }
        if !public[u] && rank[u] >= units.end {
            return Err(Error::Policy(format!(
                "{} is needed before the leaf that establishes it",
                a.names[a.units[u].0]
            )));
        }
        keep[u] = true;
        let (deps, missing) = unit_deps(&a, u, established(u));
        if missing {
            return Err(Error::Policy(format!(
                "{} refers to a constant missing from the export",
                a.names[a.units[u].0]
            )));
        }
        stack.extend(deps.into_iter().filter(|&d| !keep[d]));
    }

    if let Some(wanted) = wanted {
        // The kernel-special units stay, by their interface like any unit the leaf does not
        // establish; what only they reach goes unless it is wanted.
        let special: HashSet<usize> = KERNEL_NAMES
            .iter()
            .filter_map(|k| a.find_key(&name_key_of_str(k)))
            .map(|i| a.unit_of[i])
            .collect();
        for u in 0..n {
            if keep[u] && !established(u) && !special.contains(&u) {
                let (s, e, _) = a.units[u];
                keep[u] = a.keys[s..e].iter().any(|k| wanted.contains(k));
            }
        }
    }

    // Per kept name: whether its theorem value is replaced by a placeholder.
    let mut keep_key: HashMap<Vec<u8>, bool> = HashMap::new();
    let mut assumed = HashSet::new();
    for u in (0..n).filter(|&u| keep[u]) {
        let (s, e, _) = a.units[u];
        for key in &a.keys[s..e] {
            keep_key.insert(key.clone(), !established(u));
            if !public[u] && !established(u) {
                assumed.insert(key.clone());
            }
        }
    }
    drop(a);

    let export = rewrite(export, &keep_key)?;
    let witness = build_leaf_witness(tree, &export, &assumed)?;
    Ok(LeafPruned { export, witness })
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
        Some((
            id,
            s.get("pre")?.as_u64()?,
            NamePart::Str(s.get("str")?.as_str()?.to_string()),
        ))
    } else {
        let n = v.get("num")?;
        Some((
            id,
            n.get("pre")?.as_u64()?,
            NamePart::Num(n.get("i")?.as_u64()?),
        ))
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
        line.len() > t.len() + 3
            && line[0] == b'{'
            && line[1] == b'"'
            && &line[2..2 + t.len()] == t.as_bytes()
            && line[2 + t.len()] == b'"'
    })
}

fn decl_tag(v: &Value) -> Option<(&'static str, &Value)> {
    DECL_TAGS.iter().find_map(|t| v.get(*t).map(|b| (*t, b)))
}

fn decl_member_name_ids(v: &Value) -> Vec<u64> {
    let Some((tag, b)) = decl_tag(v) else {
        return vec![];
    };
    if tag == "inductive" {
        ["types", "ctors", "recs"]
            .iter()
            .flat_map(|f| {
                b.get(*f)
                    .and_then(Value::as_array)
                    .cloned()
                    .unwrap_or_default()
            })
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
    for r in b
        .get("rules")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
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
            "max" | "imax" => b
                .as_array_mut()
                .into_iter()
                .flatten()
                .for_each(|x| set(x, Tab::Level)),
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
    for (f, t) in [
        ("name", Tab::Name),
        ("induct", Tab::Name),
        ("type", Tab::Expr),
        ("value", Tab::Expr),
    ] {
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
/// renumber. A kept theorem whose flag is set gets `value := type`.
fn rewrite(clean: &[u8], keep_key: &HashMap<Vec<u8>, bool>) -> Result<Vec<u8>, Error> {
    let lines: Vec<&[u8]> = clean
        .split(|&b| b == b'\n')
        .filter(|l| !l.is_empty())
        .collect();
    // Pass 1: tables of references, names for keys, kept decl lines.
    let mut names: HashMap<u64, (u64, NamePart)> = HashMap::new();
    let mut refs: [HashMap<u64, Vec<(Tab, u64)>>; 3] = Default::default();
    let mut kept_decls: Vec<(usize, Value)> = Vec::new();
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
    let map = |t: Tab, i: u64| -> u64 {
        *maps[t as usize]
            .get(&i)
            .expect("reference to a live record")
    };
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
    Ok(out)
}

/// The table and id of a name/level/expr line, without a full parse.
fn record_id(line: &[u8]) -> Result<(Tab, u64), Error> {
    for (pat, t) in [
        (&b"\"in\":"[..], Tab::Name),
        (&b"\"il\":"[..], Tab::Level),
        (&b"\"ie\":"[..], Tab::Expr),
    ] {
        if let Some(p) = line.windows(pat.len()).position(|w| w == pat) {
            let digits: Vec<u8> = line[p + pat.len()..]
                .iter()
                .copied()
                .take_while(u8::is_ascii_digit)
                .collect();
            let s = std::str::from_utf8(&digits).map_err(|e| Error::Parse(e.to_string()))?;
            return Ok((t, s.parse().map_err(|_| Error::Parse("bad id".into()))?));
        }
    }
    Err(Error::Parse("record without id".into()))
}
