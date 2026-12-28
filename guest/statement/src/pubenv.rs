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

pub mod cache;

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
    build_public_env_from_safe(safe, unsafe_records_dropped, whitelist, strict)
}

/// Like [`build_public_env_with`], taking ownership of the raw NDJSON buffer so it is freed
/// before building `ExportFile` and [`Analysis`].
pub fn build_public_env_owned(
    export_ndjson_with_bodies: Vec<u8>,
    whitelist: Option<&[AxiomSpec]>,
    strict: bool,
) -> Result<PublicEnv, Error> {
    let (safe, unsafe_records_dropped) =
        if crate::canon::has_unsafe_marker(&export_ndjson_with_bodies) {
            let res = strip_unsafe(&export_ndjson_with_bodies)?;
            drop(export_ndjson_with_bodies);
            res
        } else {
            (export_ndjson_with_bodies, 0)
        };
    build_public_env_from_safe(safe, unsafe_records_dropped, whitelist, strict)
}

fn ndjson_to_binary_parallel_if_sequential(safe: &[u8]) -> Option<Vec<u8>> {
    use bin_slicer::{BackRef, RawObj, RawVal};

    struct ChunkBin {
        counts: [u64; 3],
        ranges: [Option<(u64, u64)>; 3],
        bytes: Vec<u8>,
    }

    let raw_lines: Vec<&[u8]> = safe
        .split(|&b| b == b'\n')
        .filter(|l| !l.is_empty())
        .collect();
    let meta_line = *raw_lines.first()?;
    let meta_obj: RawObj = serde_json::from_slice(meta_line).ok()?;
    let meta_bytes = match meta_obj.val {
        RawVal::Meta(m) => bin_slicer::encode_meta(&m),
        _ => return None,
    };
    let body = &raw_lines[1..];
    let chunk_size = (body.len() / crate::host_threads().saturating_mul(4).max(1)).max(4096);
    let parts = crate::par_chunks(body, chunk_size, 1, |_, slice| -> Option<ChunkBin> {
        let mut counts = [0u64; 3];
        let mut ranges: [Option<(u64, u64)>; 3] = [None, None, None];
        let mut bytes = Vec::with_capacity(slice.len() * 8);
        let id_map = |_: Tab, i: u64| i;
        for &line in slice {
            let obj: RawObj = serde_json::from_slice(line).ok()?;
            let rec = match obj.val {
                RawVal::Meta(_) => return None,
                RawVal::NameStr { pre, str } => bin_slicer::BinRec::NameStr {
                    pre,
                    s: str.into_boxed_str(),
                },
                RawVal::NameNum { pre, i } => bin_slicer::BinRec::NameNum { pre, i },
                RawVal::LevelSucc(l) => bin_slicer::BinRec::LevelSucc(l),
                RawVal::LevelMax(p) => bin_slicer::BinRec::LevelMax(p),
                RawVal::LevelIMax(p) => bin_slicer::BinRec::LevelIMax(p),
                RawVal::LevelParam(n) => bin_slicer::BinRec::LevelParam(n),
                RawVal::NatLit(s) => bin_slicer::BinRec::NatLit(
                    nanoda_lib::parser::parse_nat_literal_bytes(&s)
                        .ok()?
                        .into_boxed_slice(),
                ),
                RawVal::StrLit(s) => bin_slicer::BinRec::StrLit(s.into_boxed_str()),
                RawVal::MData { expr, .. } => bin_slicer::BinRec::MData(expr),
                RawVal::Let {
                    name,
                    ty,
                    value,
                    body,
                    nondep,
                } => bin_slicer::BinRec::Let {
                    name,
                    ty,
                    value,
                    body,
                    nondep,
                },
                RawVal::Const { name, levels } => bin_slicer::BinRec::Const {
                    name,
                    levels: levels.into_boxed_slice(),
                },
                RawVal::App { fun, arg } => bin_slicer::BinRec::App { fun, arg },
                RawVal::Pi {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => bin_slicer::BinRec::Pi {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                },
                RawVal::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => bin_slicer::BinRec::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                },
                RawVal::Proj {
                    type_name,
                    idx,
                    structure,
                } => bin_slicer::BinRec::Proj {
                    type_name,
                    idx,
                    structure,
                },
                RawVal::Sort(l) => bin_slicer::BinRec::Sort(l),
                RawVal::BVar(i) => bin_slicer::BinRec::BVar(i),
                RawVal::Axiom {
                    name,
                    uparams,
                    ty,
                    is_unsafe,
                } => bin_slicer::BinRec::Axiom {
                    name,
                    uparams: uparams.into_boxed_slice(),
                    ty,
                    is_unsafe,
                },
                RawVal::Thm {
                    name,
                    uparams,
                    ty,
                    value,
                } => bin_slicer::BinRec::Thm {
                    name,
                    uparams: uparams.into_boxed_slice(),
                    ty,
                    value,
                },
                RawVal::Defn {
                    name,
                    uparams,
                    ty,
                    value,
                    hint,
                    safety,
                } => bin_slicer::BinRec::Defn {
                    name,
                    uparams: uparams.into_boxed_slice(),
                    ty,
                    value,
                    hint,
                    safety,
                },
                RawVal::Opaque {
                    name,
                    uparams,
                    ty,
                    value,
                    is_unsafe,
                } => bin_slicer::BinRec::Opaque {
                    name,
                    uparams: uparams.into_boxed_slice(),
                    ty,
                    value,
                    is_unsafe,
                },
                RawVal::Quot {
                    name,
                    uparams,
                    ty,
                    kind,
                } => bin_slicer::BinRec::Quot {
                    name,
                    uparams: uparams.into_boxed_slice(),
                    ty,
                    kind,
                },
                RawVal::Inductive {
                    ind_vals,
                    ctor_vals,
                    rec_vals,
                } => bin_slicer::BinRec::Inductive(Box::new((ind_vals, ctor_vals, rec_vals))),
            };
            if let Some(bref) = obj.i {
                let (ti, id) = match bref {
                    BackRef::In(i) => (Tab::Name as usize, u64::from(i)),
                    BackRef::Il(i) => (Tab::Level as usize, u64::from(i)),
                    BackRef::Ie(i) => (Tab::Expr as usize, u64::from(i)),
                };
                match &mut ranges[ti] {
                    None => ranges[ti] = Some((id, id)),
                    Some((_, prev)) => {
                        if id != *prev + 1 {
                            return None;
                        }
                        *prev = id;
                    }
                }
                counts[ti] += 1;
            }
            rec.encode_mapped(false, &id_map, &mut bytes);
        }
        Some(ChunkBin {
            counts,
            ranges,
            bytes,
        })
    });

    let mut chunks = Vec::with_capacity(parts.len());
    let mut next_id = [1u64, 1u64, 0u64];
    let mut total_bytes = meta_bytes.len();
    for part in parts {
        let part = part?;
        for ti in 0..3 {
            if let Some((first, last)) = part.ranges[ti] {
                if first != next_id[ti] || last + 1 != first + part.counts[ti] {
                    return None;
                }
                next_id[ti] = last + 1;
            }
        }
        total_bytes += part.bytes.len();
        chunks.push(part.bytes);
    }

    let mut out = Vec::with_capacity(total_bytes);
    out.extend_from_slice(&meta_bytes);
    for b in chunks {
        out.extend_from_slice(&b);
    }
    Some(out)
}

fn parse_safe_ndjson_fast(safe: &[u8]) -> Result<nanoda_lib::util::ExportFile<'static>, Error> {
    if safe.len() >= (1 << 20) && crate::host_threads() > 1 {
        if let Some(bin) = ndjson_to_binary_parallel_if_sequential(safe) {
            if let Ok((ef, _)) = crate::canon::parse_export_binary(&bin) {
                return Ok(ef);
            }
        }
    }
    parse_export(safe)
}

fn build_public_env_from_safe(
    safe: Vec<u8>,
    unsafe_records_dropped: usize,
    whitelist: Option<&[AxiomSpec]>,
    strict: bool,
) -> Result<PublicEnv, Error> {
    let ef = if safe.len() >= (1 << 20) && crate::host_threads() > 1 {
        if let Some(bin) = ndjson_to_binary_parallel_if_sequential(&safe) {
            // Free the multi-GiB raw NDJSON buffer before building `ExportFile`.
            drop(safe);
            let (ef, _) = crate::canon::parse_export_binary(&bin)?;
            drop(bin);
            ef
        } else {
            let ef = parse_export(&safe)?;
            drop(safe);
            ef
        }
    } else {
        let ef = parse_export(&safe)?;
        drop(safe);
        ef
    };
    let a = Analysis::new_host(&ef)?;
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

/// [`Pruned`] together with the already-encoded binary (`NDBX\x01`) guest export, avoiding a
/// second full NDJSON parse on the prover host.
pub struct PrunedWithBinary {
    pub export: Vec<u8>,
    pub export_bin: Vec<u8>,
    pub witness: PublicWitness,
}

/// Keep every private unit with everything checking it needs; of the public units keep only what
/// stating them needs (types, definition values, inductive structure). A kept public theorem's
/// value is replaced by its own type: a placeholder, since the guest loads public theorems as
/// axioms of their type. Kernel-special names present in the export are kept. Names, levels and
/// expressions are renumbered densely in original order. The witness has one entry per member
/// name of every kept unit.
pub fn prune_for_guest(full_closure_export: &[u8], tree: &PublicEnvTree) -> Result<Pruned, Error> {
    let pruned = prune_for_guest_with_binary(full_closure_export, tree)?;
    Ok(Pruned {
        export: pruned.export,
        witness: pruned.witness,
    })
}

/// [`prune_for_guest`] producing both the NDJSON guest export and its binary encoding in one
/// multi-threaded pass.
pub fn prune_for_guest_with_binary(
    full_closure_export: &[u8],
    tree: &PublicEnvTree,
) -> Result<PrunedWithBinary, Error> {
    if crate::canon::has_unsafe_marker(full_closure_export) {
        return Err(Error::Policy(
            "export has unsafe/partial declarations".into(),
        ));
    }
    let raw = parse_raw_export_parallel(full_closure_export)?;
    let ef = match encode_raw_if_sequential(&raw).and_then(|bin| {
        crate::canon::parse_export_binary(&bin)
            .ok()
            .map(|(ef, _)| ef)
    }) {
        Some(ef) => ef,
        None => parse_safe_ndjson_fast(full_closure_export)?,
    };
    let a = Analysis::new_host_with_tree(&ef, Some(tree))?;
    drop(ef);
    let RawParsedExport {
        meta_line,
        meta_bytes,
        lines: parsed_lines,
    } = raw;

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

    let mut kept_members = Vec::new();
    for u in (0..n).filter(|&u| keep[u]) {
        let (s, e, _) = a.units[u];
        let is_pub = public[u];
        for i in s..e {
            kept_members.push((i, is_pub));
        }
    }

    enum MemberProof {
        Public(Vec<u8>, MembershipProof),
        Private(Vec<u8>, NonMembershipProof),
    }
    let chunks = crate::par_chunks(
        &kept_members,
        256,
        1,
        |_, slice| -> Result<Vec<MemberProof>, Error> {
            let mut part = Vec::with_capacity(slice.len());
            for &(i, is_pub) in slice {
                let key = &a.keys[i];
                if is_pub {
                    let p = tree.membership(key).expect("public key is in the tree");
                    part.push(MemberProof::Public(key.clone(), p));
                } else {
                    let p = tree.non_membership(key).ok_or_else(|| {
                        Error::Witness(format!(
                            "private declaration {} reuses a public name",
                            a.names[i]
                        ))
                    })?;
                    part.push(MemberProof::Private(key.clone(), p));
                }
            }
            Ok(part)
        },
    );

    let mut witness = PublicWitness {
        leaf_count: tree.len(),
        ..Default::default()
    };
    let mut keep_key: HashMap<Vec<u8>, bool> = HashMap::with_capacity(kept_members.len());
    for chunk in chunks {
        for item in chunk? {
            match item {
                MemberProof::Public(key, p) => {
                    keep_key.insert(key.clone(), true);
                    witness.public.push((key, p));
                }
                MemberProof::Private(key, p) => {
                    keep_key.insert(key.clone(), false);
                    witness.private.push((key, p));
                }
            }
        }
    }
    drop(a);

    let (export, export_bin) =
        rewrite_parsed_with_binary(meta_line, &meta_bytes, parsed_lines, &keep_key)?;
    Ok(PrunedWithBinary {
        export,
        export_bin,
        witness,
    })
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

/// Serialize a [`crate::GuestRequest`] for the guest (host side).
pub fn encode_request(request: &crate::GuestRequest) -> Vec<u8> {
    bincode::serialize(request).expect("request serializes")
}

/// Format the display name of the declaration at `index` of an NDJSON export directly from the
/// parsed DAG, without running `Analysis::new` (which hashes every expression with SHA-256).
pub fn declaration_name_at(export_ndjson: &[u8], index: usize) -> Option<String> {
    use nanoda_lib::name::Name;
    let ef = parse_export(export_ndjson).ok()?;
    let (&name_ptr, _) = ef.declars.get_index(index)?;
    Some(ef.with_ctx(|ctx| {
        let mut comps = Vec::new();
        let mut cur = name_ptr;
        loop {
            match ctx.read_name(cur) {
                Name::Anon => break,
                Name::Str(pfx, s, _) => {
                    let s = ctx.read_string(s);
                    let is_canonical_num = !s.is_empty()
                        && (s == "0"
                            || (!s.starts_with('0') && s.bytes().all(|b| b.is_ascii_digit())))
                        && s.parse::<u64>().is_ok();
                    if s.is_empty() || s.contains('.') || is_canonical_num {
                        comps.push(format!("\u{ab}{s}\u{bb}"));
                    } else {
                        comps.push(s.to_string());
                    }
                    cur = pfx;
                }
                Name::Num(pfx, n, _) => {
                    comps.push(n.to_string());
                    cur = pfx;
                }
            }
        }
        comps.reverse();
        comps.join(".")
    }))
}

/// Binary leaf export, witness, and declaration names in leaf export order, produced directly
/// by [`LeafSlicer::slice_leaf_binary`] without an intermediate NDJSON round-trip.
pub struct LeafSlicedBinary {
    pub export_bin: Vec<u8>,
    pub witness: LeafWitness,
    pub decl_names: Vec<String>,
}

mod bin_slicer {
    use super::Tab;
    use serde::Deserialize;

    pub const MAGIC: &[u8; 5] = b"NDBX\x01";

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

    #[derive(Deserialize)]
    struct LeanMeta {
        version: String,
        githash: String,
    }

    #[derive(Deserialize)]
    struct ExporterMeta {
        name: String,
        version: String,
    }

    #[derive(Deserialize)]
    struct FormatMeta {
        version: String,
    }

    #[derive(Deserialize)]
    pub struct FileMeta {
        lean: LeanMeta,
        exporter: ExporterMeta,
        format: FormatMeta,
    }

    #[derive(Clone, Copy, Deserialize)]
    pub enum BinderStyle {
        #[serde(rename = "default")]
        Default,
        #[serde(rename = "implicit")]
        Implicit,
        #[serde(rename = "strictImplicit")]
        StrictImplicit,
        #[serde(rename = "instImplicit")]
        InstanceImplicit,
    }

    #[derive(Clone, Copy, Deserialize)]
    pub enum Hint {
        #[serde(rename = "opaque")]
        Opaque,
        #[serde(rename = "regular")]
        Regular(u32),
        #[serde(rename = "abbrev")]
        Abbrev,
    }

    #[derive(Clone, Copy, Deserialize)]
    pub enum Safety {
        #[serde(rename = "unsafe")]
        Unsafe,
        #[serde(rename = "safe")]
        Safe,
        #[serde(rename = "partial")]
        Partial,
    }

    #[derive(Clone, Copy, Deserialize)]
    pub enum QuotKind {
        #[serde(rename = "type")]
        Ty,
        #[serde(rename = "ctor")]
        Ctor,
        #[serde(rename = "lift")]
        Lift,
        #[serde(rename = "ind")]
        Ind,
    }

    #[derive(Deserialize)]
    pub struct RecRule {
        pub ctor: u32,
        pub nfields: u16,
        pub rhs: u32,
    }

    #[derive(Deserialize)]
    pub struct IndInfo {
        pub name: u32,
        #[serde(rename = "levelParams")]
        pub uparams: Vec<u32>,
        #[serde(rename = "type")]
        pub ty: u32,
        pub all: Vec<u32>,
        pub ctors: Vec<u32>,
        #[serde(rename = "isRec")]
        pub is_rec: bool,
        #[serde(rename = "isReflexive")]
        pub is_reflexive: bool,
        #[serde(rename = "numIndices")]
        pub num_indices: u16,
        #[serde(rename = "numNested")]
        pub num_nested: u16,
        #[serde(rename = "numParams")]
        pub num_params: u16,
        #[serde(rename = "isUnsafe")]
        pub is_unsafe: bool,
    }

    #[derive(Deserialize)]
    pub struct CtorInfo {
        pub name: u32,
        #[serde(rename = "levelParams")]
        pub uparams: Vec<u32>,
        #[serde(rename = "type")]
        pub ty: u32,
        #[serde(rename = "isUnsafe")]
        pub is_unsafe: bool,
        pub cidx: u16,
        #[serde(rename = "numParams")]
        pub num_params: u16,
        #[serde(rename = "numFields")]
        pub num_fields: u16,
        pub induct: u32,
    }

    #[derive(Deserialize)]
    pub struct RecInfo {
        pub name: u32,
        #[serde(rename = "levelParams")]
        pub uparams: Vec<u32>,
        #[serde(rename = "type")]
        pub ty: u32,
        #[serde(rename = "isUnsafe")]
        pub is_unsafe: bool,
        #[serde(rename = "numParams")]
        pub num_params: u16,
        #[serde(rename = "numIndices")]
        pub num_indices: u16,
        #[serde(rename = "numMotives")]
        pub num_motives: u16,
        #[serde(rename = "numMinors")]
        pub num_minors: u16,
        pub rules: Vec<RecRule>,
        pub all: Vec<u32>,
        pub k: bool,
    }

    #[derive(Deserialize)]
    pub enum BackRef {
        #[serde(rename = "in")]
        In(u32),
        #[serde(rename = "il")]
        Il(u32),
        #[serde(rename = "ie")]
        Ie(u32),
    }

    #[derive(Deserialize)]
    pub struct RawObj {
        #[serde(flatten)]
        pub val: RawVal,
        #[serde(flatten)]
        pub i: Option<BackRef>,
    }

    #[derive(Deserialize)]
    pub enum RawVal {
        #[serde(rename = "meta")]
        Meta(FileMeta),
        #[serde(rename = "str")]
        NameStr { pre: u32, str: String },
        #[serde(rename = "num")]
        NameNum { pre: u32, i: u32 },
        #[serde(rename = "succ")]
        LevelSucc(u32),
        #[serde(rename = "max")]
        LevelMax([u32; 2]),
        #[serde(rename = "imax")]
        LevelIMax([u32; 2]),
        #[serde(rename = "param")]
        LevelParam(u32),
        #[serde(rename = "natVal")]
        NatLit(String),
        #[serde(rename = "strVal")]
        StrLit(String),
        #[serde(rename = "mdata")]
        MData {
            expr: u32,
            #[allow(dead_code)]
            data: serde_json::Value,
        },
        #[serde(rename = "letE")]
        Let {
            name: u32,
            #[serde(rename = "type")]
            ty: u32,
            value: u32,
            body: u32,
            nondep: bool,
        },
        #[serde(rename = "const")]
        Const {
            name: u32,
            #[serde(rename = "us")]
            levels: Vec<u32>,
        },
        #[serde(rename = "app")]
        App {
            #[serde(rename = "fn")]
            fun: u32,
            arg: u32,
        },
        #[serde(rename = "forallE")]
        Pi {
            #[serde(rename = "name")]
            binder_name: u32,
            #[serde(rename = "type")]
            binder_type: u32,
            body: u32,
            #[serde(rename = "binderInfo")]
            binder_info: BinderStyle,
        },
        #[serde(rename = "lam")]
        Lam {
            #[serde(rename = "name")]
            binder_name: u32,
            #[serde(rename = "type")]
            binder_type: u32,
            body: u32,
            #[serde(rename = "binderInfo")]
            binder_info: BinderStyle,
        },
        #[serde(rename = "proj")]
        Proj {
            #[serde(rename = "typeName")]
            type_name: u32,
            idx: u32,
            #[serde(rename = "struct")]
            structure: u32,
        },
        #[serde(rename = "sort")]
        Sort(u32),
        #[serde(rename = "bvar")]
        BVar(u16),
        #[serde(rename = "axiom")]
        Axiom {
            name: u32,
            #[serde(rename = "levelParams")]
            uparams: Vec<u32>,
            #[serde(rename = "type")]
            ty: u32,
            #[serde(rename = "isUnsafe")]
            is_unsafe: bool,
        },
        #[serde(rename = "thm")]
        Thm {
            name: u32,
            #[serde(rename = "levelParams")]
            uparams: Vec<u32>,
            #[serde(rename = "type")]
            ty: u32,
            value: u32,
        },
        #[serde(rename = "def")]
        Defn {
            name: u32,
            #[serde(rename = "levelParams")]
            uparams: Vec<u32>,
            #[serde(rename = "type")]
            ty: u32,
            value: u32,
            #[serde(rename = "hints")]
            hint: Hint,
            safety: Safety,
        },
        #[serde(rename = "opaque")]
        Opaque {
            name: u32,
            #[serde(rename = "levelParams")]
            uparams: Vec<u32>,
            #[serde(rename = "type")]
            ty: u32,
            value: u32,
            #[serde(rename = "isUnsafe")]
            is_unsafe: bool,
        },
        #[serde(rename = "quot")]
        Quot {
            name: u32,
            #[serde(rename = "levelParams")]
            uparams: Vec<u32>,
            #[serde(rename = "type")]
            ty: u32,
            kind: QuotKind,
        },
        #[serde(rename = "inductive")]
        Inductive {
            #[serde(rename = "types")]
            ind_vals: Vec<IndInfo>,
            #[serde(rename = "ctors")]
            ctor_vals: Vec<CtorInfo>,
            #[serde(rename = "recs")]
            rec_vals: Vec<RecInfo>,
        },
    }

    pub enum BinRec {
        NameStr {
            pre: u32,
            s: Box<str>,
        },
        NameNum {
            pre: u32,
            i: u32,
        },
        LevelSucc(u32),
        LevelMax([u32; 2]),
        LevelIMax([u32; 2]),
        LevelParam(u32),
        NatLit(Box<[u8]>),
        StrLit(Box<str>),
        MData(u32),
        Let {
            name: u32,
            ty: u32,
            value: u32,
            body: u32,
            nondep: bool,
        },
        Const {
            name: u32,
            levels: Box<[u32]>,
        },
        App {
            fun: u32,
            arg: u32,
        },
        Pi {
            binder_name: u32,
            binder_type: u32,
            body: u32,
            binder_info: BinderStyle,
        },
        Lam {
            binder_name: u32,
            binder_type: u32,
            body: u32,
            binder_info: BinderStyle,
        },
        Proj {
            type_name: u32,
            idx: u32,
            structure: u32,
        },
        Sort(u32),
        BVar(u16),
        Axiom {
            name: u32,
            uparams: Box<[u32]>,
            ty: u32,
            is_unsafe: bool,
        },
        Thm {
            name: u32,
            uparams: Box<[u32]>,
            ty: u32,
            value: u32,
        },
        Defn {
            name: u32,
            uparams: Box<[u32]>,
            ty: u32,
            value: u32,
            hint: Hint,
            safety: Safety,
        },
        Opaque {
            name: u32,
            uparams: Box<[u32]>,
            ty: u32,
            value: u32,
            is_unsafe: bool,
        },
        Quot {
            name: u32,
            uparams: Box<[u32]>,
            ty: u32,
            kind: QuotKind,
        },
        Inductive(Box<(Vec<IndInfo>, Vec<CtorInfo>, Vec<RecInfo>)>),
    }

    #[inline]
    fn put_u(out: &mut Vec<u8>, mut x: u64) {
        loop {
            let b = (x & 0x7f) as u8;
            x >>= 7;
            if x == 0 {
                out.push(b);
                return;
            }
            out.push(b | 0x80);
        }
    }

    #[inline]
    fn put_bytes(out: &mut Vec<u8>, b: &[u8]) {
        put_u(out, b.len() as u64);
        out.extend_from_slice(b);
    }

    #[inline]
    fn put_s(out: &mut Vec<u8>, s: &str) {
        put_bytes(out, s.as_bytes());
    }

    #[inline]
    fn put_mapped_v(out: &mut Vec<u8>, tab: Tab, xs: &[u32], map: &impl Fn(Tab, u64) -> u64) {
        put_u(out, xs.len() as u64);
        for &x in xs {
            put_u(out, map(tab, u64::from(x)));
        }
    }

    #[inline]
    fn put_binder(out: &mut Vec<u8>, b: BinderStyle) {
        out.push(match b {
            BinderStyle::Default => 0,
            BinderStyle::Implicit => 1,
            BinderStyle::StrictImplicit => 2,
            BinderStyle::InstanceImplicit => 3,
        });
    }

    pub fn encode_meta(meta: &FileMeta) -> Vec<u8> {
        let mut out = Vec::with_capacity(64);
        out.extend_from_slice(MAGIC);
        out.push(tag::META);
        put_s(&mut out, &meta.lean.version);
        put_s(&mut out, &meta.lean.githash);
        put_s(&mut out, &meta.exporter.name);
        put_s(&mut out, &meta.exporter.version);
        put_s(&mut out, &meta.format.version);
        out
    }

    impl BinRec {
        pub fn first_decl_name_id(&self) -> Option<u64> {
            match self {
                BinRec::Axiom { name, .. }
                | BinRec::Thm { name, .. }
                | BinRec::Defn { name, .. }
                | BinRec::Opaque { name, .. }
                | BinRec::Quot { name, .. } => Some(u64::from(*name)),
                BinRec::Inductive(b) => {
                    b.0.first()
                        .map(|x| u64::from(x.name))
                        .or_else(|| b.1.first().map(|x| u64::from(x.name)))
                        .or_else(|| b.2.first().map(|x| u64::from(x.name)))
                }
                _ => None,
            }
        }

        pub fn push_refs(&self, stub_thm: bool, out: &mut Vec<(Tab, u64)>) {
            match self {
                BinRec::NameStr { pre, .. } | BinRec::NameNum { pre, .. } => {
                    out.push((Tab::Name, u64::from(*pre)));
                }
                BinRec::LevelSucc(l) | BinRec::Sort(l) => {
                    out.push((Tab::Level, u64::from(*l)));
                }
                BinRec::LevelMax([a, b]) | BinRec::LevelIMax([a, b]) => {
                    out.push((Tab::Level, u64::from(*a)));
                    out.push((Tab::Level, u64::from(*b)));
                }
                BinRec::LevelParam(n) => out.push((Tab::Name, u64::from(*n))),
                BinRec::NatLit(_) | BinRec::StrLit(_) | BinRec::BVar(_) => {}
                BinRec::MData(e) => out.push((Tab::Expr, u64::from(*e))),
                BinRec::Let {
                    name,
                    ty,
                    value,
                    body,
                    ..
                } => {
                    out.push((Tab::Name, u64::from(*name)));
                    out.push((Tab::Expr, u64::from(*ty)));
                    out.push((Tab::Expr, u64::from(*value)));
                    out.push((Tab::Expr, u64::from(*body)));
                }
                BinRec::Const { name, levels } => {
                    out.push((Tab::Name, u64::from(*name)));
                    for &l in levels.iter() {
                        out.push((Tab::Level, u64::from(l)));
                    }
                }
                BinRec::App { fun, arg } => {
                    out.push((Tab::Expr, u64::from(*fun)));
                    out.push((Tab::Expr, u64::from(*arg)));
                }
                BinRec::Pi {
                    binder_name,
                    binder_type,
                    body,
                    ..
                }
                | BinRec::Lam {
                    binder_name,
                    binder_type,
                    body,
                    ..
                } => {
                    out.push((Tab::Name, u64::from(*binder_name)));
                    out.push((Tab::Expr, u64::from(*binder_type)));
                    out.push((Tab::Expr, u64::from(*body)));
                }
                BinRec::Proj {
                    type_name,
                    structure,
                    ..
                } => {
                    out.push((Tab::Name, u64::from(*type_name)));
                    out.push((Tab::Expr, u64::from(*structure)));
                }
                BinRec::Axiom {
                    name, uparams, ty, ..
                }
                | BinRec::Quot {
                    name, uparams, ty, ..
                } => {
                    out.push((Tab::Name, u64::from(*name)));
                    for &p in uparams.iter() {
                        out.push((Tab::Name, u64::from(p)));
                    }
                    out.push((Tab::Expr, u64::from(*ty)));
                }
                BinRec::Thm {
                    name,
                    uparams,
                    ty,
                    value,
                } => {
                    out.push((Tab::Name, u64::from(*name)));
                    for &p in uparams.iter() {
                        out.push((Tab::Name, u64::from(p)));
                    }
                    out.push((Tab::Expr, u64::from(*ty)));
                    if !stub_thm {
                        out.push((Tab::Expr, u64::from(*value)));
                    }
                }
                BinRec::Defn {
                    name,
                    uparams,
                    ty,
                    value,
                    ..
                }
                | BinRec::Opaque {
                    name,
                    uparams,
                    ty,
                    value,
                    ..
                } => {
                    out.push((Tab::Name, u64::from(*name)));
                    for &p in uparams.iter() {
                        out.push((Tab::Name, u64::from(p)));
                    }
                    out.push((Tab::Expr, u64::from(*ty)));
                    out.push((Tab::Expr, u64::from(*value)));
                }
                BinRec::Inductive(b) => {
                    for t in &b.0 {
                        out.push((Tab::Name, u64::from(t.name)));
                        for &p in &t.uparams {
                            out.push((Tab::Name, u64::from(p)));
                        }
                        out.push((Tab::Expr, u64::from(t.ty)));
                        for &a in &t.all {
                            out.push((Tab::Name, u64::from(a)));
                        }
                        for &c in &t.ctors {
                            out.push((Tab::Name, u64::from(c)));
                        }
                    }
                    for c in &b.1 {
                        out.push((Tab::Name, u64::from(c.name)));
                        for &p in &c.uparams {
                            out.push((Tab::Name, u64::from(p)));
                        }
                        out.push((Tab::Expr, u64::from(c.ty)));
                        out.push((Tab::Name, u64::from(c.induct)));
                    }
                    for r in &b.2 {
                        out.push((Tab::Name, u64::from(r.name)));
                        for &p in &r.uparams {
                            out.push((Tab::Name, u64::from(p)));
                        }
                        out.push((Tab::Expr, u64::from(r.ty)));
                        for rule in &r.rules {
                            out.push((Tab::Name, u64::from(rule.ctor)));
                            out.push((Tab::Expr, u64::from(rule.rhs)));
                        }
                        for &a in &r.all {
                            out.push((Tab::Name, u64::from(a)));
                        }
                    }
                }
            }
        }

        pub fn encode_mapped(
            &self,
            stub_thm: bool,
            map: &impl Fn(Tab, u64) -> u64,
            out: &mut Vec<u8>,
        ) {
            match self {
                BinRec::NameStr { pre, s } => {
                    out.push(tag::NAME_STR);
                    put_u(out, map(Tab::Name, u64::from(*pre)));
                    put_s(out, s);
                }
                BinRec::NameNum { pre, i } => {
                    out.push(tag::NAME_NUM);
                    put_u(out, map(Tab::Name, u64::from(*pre)));
                    put_u(out, u64::from(*i));
                }
                BinRec::LevelSucc(l) => {
                    out.push(tag::LVL_SUCC);
                    put_u(out, map(Tab::Level, u64::from(*l)));
                }
                BinRec::LevelMax([l, r]) => {
                    out.push(tag::LVL_MAX);
                    put_u(out, map(Tab::Level, u64::from(*l)));
                    put_u(out, map(Tab::Level, u64::from(*r)));
                }
                BinRec::LevelIMax([l, r]) => {
                    out.push(tag::LVL_IMAX);
                    put_u(out, map(Tab::Level, u64::from(*l)));
                    put_u(out, map(Tab::Level, u64::from(*r)));
                }
                BinRec::LevelParam(n) => {
                    out.push(tag::LVL_PARAM);
                    put_u(out, map(Tab::Name, u64::from(*n)));
                }
                BinRec::NatLit(bytes) => {
                    out.push(tag::NAT_LIT);
                    put_bytes(out, bytes);
                }
                BinRec::StrLit(s) => {
                    out.push(tag::STR_LIT);
                    put_s(out, s);
                }
                BinRec::MData(e) => {
                    out.push(tag::MDATA);
                    put_u(out, map(Tab::Expr, u64::from(*e)));
                }
                BinRec::Let {
                    name,
                    ty,
                    value,
                    body,
                    nondep,
                } => {
                    out.push(tag::LET);
                    put_u(out, map(Tab::Name, u64::from(*name)));
                    put_u(out, map(Tab::Expr, u64::from(*ty)));
                    put_u(out, map(Tab::Expr, u64::from(*value)));
                    put_u(out, map(Tab::Expr, u64::from(*body)));
                    out.push(u8::from(*nondep));
                }
                BinRec::Const { name, levels } => {
                    out.push(tag::CONST);
                    put_u(out, map(Tab::Name, u64::from(*name)));
                    put_mapped_v(out, Tab::Level, levels, map);
                }
                BinRec::App { fun, arg } => {
                    out.push(tag::APP);
                    put_u(out, map(Tab::Expr, u64::from(*fun)));
                    put_u(out, map(Tab::Expr, u64::from(*arg)));
                }
                BinRec::Pi {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    out.push(tag::PI);
                    put_u(out, map(Tab::Name, u64::from(*binder_name)));
                    put_u(out, map(Tab::Expr, u64::from(*binder_type)));
                    put_u(out, map(Tab::Expr, u64::from(*body)));
                    put_binder(out, *binder_info);
                }
                BinRec::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    out.push(tag::LAM);
                    put_u(out, map(Tab::Name, u64::from(*binder_name)));
                    put_u(out, map(Tab::Expr, u64::from(*binder_type)));
                    put_u(out, map(Tab::Expr, u64::from(*body)));
                    put_binder(out, *binder_info);
                }
                BinRec::Proj {
                    type_name,
                    idx,
                    structure,
                } => {
                    out.push(tag::PROJ);
                    put_u(out, map(Tab::Name, u64::from(*type_name)));
                    put_u(out, u64::from(*idx));
                    put_u(out, map(Tab::Expr, u64::from(*structure)));
                }
                BinRec::Sort(l) => {
                    out.push(tag::SORT);
                    put_u(out, map(Tab::Level, u64::from(*l)));
                }
                BinRec::BVar(i) => {
                    out.push(tag::BVAR);
                    put_u(out, u64::from(*i));
                }
                BinRec::Axiom {
                    name,
                    uparams,
                    ty,
                    is_unsafe,
                } => {
                    out.push(tag::AXIOM);
                    put_u(out, map(Tab::Name, u64::from(*name)));
                    put_mapped_v(out, Tab::Name, uparams, map);
                    put_u(out, map(Tab::Expr, u64::from(*ty)));
                    out.push(u8::from(*is_unsafe));
                }
                BinRec::Thm {
                    name,
                    uparams,
                    ty,
                    value,
                } => {
                    out.push(tag::THM);
                    put_u(out, map(Tab::Name, u64::from(*name)));
                    put_mapped_v(out, Tab::Name, uparams, map);
                    let mapped_ty = map(Tab::Expr, u64::from(*ty));
                    put_u(out, mapped_ty);
                    put_u(
                        out,
                        if stub_thm {
                            mapped_ty
                        } else {
                            map(Tab::Expr, u64::from(*value))
                        },
                    );
                }
                BinRec::Defn {
                    name,
                    uparams,
                    ty,
                    value,
                    hint,
                    safety,
                } => {
                    out.push(tag::DEFN);
                    put_u(out, map(Tab::Name, u64::from(*name)));
                    put_mapped_v(out, Tab::Name, uparams, map);
                    put_u(out, map(Tab::Expr, u64::from(*ty)));
                    put_u(out, map(Tab::Expr, u64::from(*value)));
                    match hint {
                        Hint::Opaque => out.push(0),
                        Hint::Abbrev => out.push(1),
                        Hint::Regular(h) => {
                            out.push(2);
                            put_u(out, u64::from(*h));
                        }
                    }
                    out.push(match safety {
                        Safety::Safe => 0,
                        Safety::Unsafe => 1,
                        Safety::Partial => 2,
                    });
                }
                BinRec::Opaque {
                    name,
                    uparams,
                    ty,
                    value,
                    is_unsafe,
                } => {
                    out.push(tag::OPAQUE);
                    put_u(out, map(Tab::Name, u64::from(*name)));
                    put_mapped_v(out, Tab::Name, uparams, map);
                    put_u(out, map(Tab::Expr, u64::from(*ty)));
                    put_u(out, map(Tab::Expr, u64::from(*value)));
                    out.push(u8::from(*is_unsafe));
                }
                BinRec::Quot {
                    name,
                    uparams,
                    ty,
                    kind,
                } => {
                    out.push(tag::QUOT);
                    put_u(out, map(Tab::Name, u64::from(*name)));
                    put_mapped_v(out, Tab::Name, uparams, map);
                    put_u(out, map(Tab::Expr, u64::from(*ty)));
                    out.push(match kind {
                        QuotKind::Ty => 0,
                        QuotKind::Ctor => 1,
                        QuotKind::Lift => 2,
                        QuotKind::Ind => 3,
                    });
                }
                BinRec::Inductive(b) => {
                    out.push(tag::INDUCTIVE);
                    put_u(out, b.0.len() as u64);
                    for t in &b.0 {
                        put_u(out, map(Tab::Name, u64::from(t.name)));
                        put_mapped_v(out, Tab::Name, &t.uparams, map);
                        put_u(out, map(Tab::Expr, u64::from(t.ty)));
                        put_mapped_v(out, Tab::Name, &t.all, map);
                        put_mapped_v(out, Tab::Name, &t.ctors, map);
                        out.push(u8::from(t.is_rec));
                        out.push(u8::from(t.is_reflexive));
                        put_u(out, u64::from(t.num_indices));
                        put_u(out, u64::from(t.num_nested));
                        put_u(out, u64::from(t.num_params));
                        out.push(u8::from(t.is_unsafe));
                    }
                    put_u(out, b.1.len() as u64);
                    for c in &b.1 {
                        put_u(out, map(Tab::Name, u64::from(c.name)));
                        put_mapped_v(out, Tab::Name, &c.uparams, map);
                        put_u(out, map(Tab::Expr, u64::from(c.ty)));
                        out.push(u8::from(c.is_unsafe));
                        put_u(out, u64::from(c.cidx));
                        put_u(out, u64::from(c.num_params));
                        put_u(out, u64::from(c.num_fields));
                        put_u(out, map(Tab::Name, u64::from(c.induct)));
                    }
                    put_u(out, b.2.len() as u64);
                    for r in &b.2 {
                        put_u(out, map(Tab::Name, u64::from(r.name)));
                        put_mapped_v(out, Tab::Name, &r.uparams, map);
                        put_u(out, map(Tab::Expr, u64::from(r.ty)));
                        out.push(u8::from(r.is_unsafe));
                        put_u(out, u64::from(r.num_params));
                        put_u(out, u64::from(r.num_indices));
                        put_u(out, u64::from(r.num_motives));
                        put_u(out, u64::from(r.num_minors));
                        put_u(out, r.rules.len() as u64);
                        for rule in &r.rules {
                            put_u(out, map(Tab::Name, u64::from(rule.ctor)));
                            put_u(out, u64::from(rule.nfields));
                            put_u(out, map(Tab::Expr, u64::from(rule.rhs)));
                        }
                        put_mapped_v(out, Tab::Name, &r.all, map);
                        out.push(u8::from(r.k));
                    }
                }
            }
        }
    }
}

enum SlicerLine<'a> {
    Table {
        tab: Tab,
        id: u64,
        raw: &'a [u8],
        rec: bin_slicer::BinRec,
    },
    Decl {
        unit: Option<usize>,
        is_thm: bool,
        raw: &'a [u8],
        rec: bin_slicer::BinRec,
    },
}

/// The references one line of the export makes, each a table and an id in it.
type Refs = Vec<(Tab, u64)>;

/// Pre-indexed guest export for cutting many leaves of one `--split` proof without re-parsing
/// `guest_export`, re-running [`Analysis::new`], retaining JSON DOMs in memory, or re-parsing
/// each rewritten leaf in [`build_leaf_witness`] on every leaf.
pub struct LeafSlicer<'a> {
    tree: &'a PublicEnvTree,
    a: Analysis,
    public: Vec<bool>,
    private: Vec<usize>,
    rank: Vec<usize>,
    kernel_units: Vec<usize>,
    deps_no_proof: Vec<(Vec<usize>, bool)>,
    deps_with_proof: Vec<(Vec<usize>, bool)>,
    meta_line: &'a [u8],
    meta_bytes: Vec<u8>,
    lines: Vec<SlicerLine<'a>>,
    dense_refs: Option<[Vec<Refs>; 3]>,
    sparse_refs: [HashMap<u64, Refs>; 3],
}

enum LeafSelection {
    Dense {
        live_bits: [Vec<bool>; 3],
        remap: [Vec<u64>; 3],
    },
    Sparse {
        live: [HashSet<u64>; 3],
        maps: [HashMap<u64, u64>; 3],
    },
}

enum ParsedRawLine<'a> {
    Table {
        tab: Tab,
        id: u64,
        name_entry: Option<(u64, (u64, NamePart))>,
        refs: Refs,
        raw: &'a [u8],
        rec: bin_slicer::BinRec,
    },
    Decl {
        first_name: u64,
        is_thm: bool,
        raw: &'a [u8],
        rec: bin_slicer::BinRec,
    },
}

struct RawParsedExport<'a> {
    meta_line: &'a [u8],
    meta_bytes: Vec<u8>,
    lines: Vec<ParsedRawLine<'a>>,
}

fn parse_raw_export_parallel<'a>(export: &'a [u8]) -> Result<RawParsedExport<'a>, Error> {
    use bin_slicer::{BackRef, BinRec, RawObj, RawVal};

    let raw_lines: Vec<&'a [u8]> = export
        .split(|&b| b == b'\n')
        .filter(|l| !l.is_empty())
        .collect();
    let meta_line = *raw_lines
        .first()
        .ok_or_else(|| Error::Parse("empty export".into()))?;
    let meta_obj: RawObj =
        serde_json::from_slice(meta_line).map_err(|e| Error::Parse(e.to_string()))?;
    let meta_bytes = match meta_obj.val {
        RawVal::Meta(m) => bin_slicer::encode_meta(&m),
        _ => return Err(Error::Parse("first export record is not metadata".into())),
    };

    let parse_one = |li: usize, line: &'a [u8]| -> Result<ParsedRawLine<'a>, Error> {
        let obj: RawObj = serde_json::from_slice(line).map_err(|e| Error::Parse(e.to_string()))?;
        let mut name_entry = None;
        let (is_decl, is_thm, rec) = match obj.val {
            RawVal::Meta(_) => {
                return Err(Error::Parse(format!(
                    "unexpected metadata record on line {}",
                    li + 1
                )));
            }
            RawVal::NameStr { pre, str } => {
                if let Some(BackRef::In(id)) = obj.i {
                    name_entry =
                        Some((u64::from(id), (u64::from(pre), NamePart::Str(str.clone()))));
                }
                (
                    false,
                    false,
                    BinRec::NameStr {
                        pre,
                        s: str.into_boxed_str(),
                    },
                )
            }
            RawVal::NameNum { pre, i } => {
                if let Some(BackRef::In(id)) = obj.i {
                    name_entry =
                        Some((u64::from(id), (u64::from(pre), NamePart::Num(u64::from(i)))));
                }
                (false, false, BinRec::NameNum { pre, i })
            }
            RawVal::LevelSucc(l) => (false, false, BinRec::LevelSucc(l)),
            RawVal::LevelMax(p) => (false, false, BinRec::LevelMax(p)),
            RawVal::LevelIMax(p) => (false, false, BinRec::LevelIMax(p)),
            RawVal::LevelParam(n) => (false, false, BinRec::LevelParam(n)),
            RawVal::NatLit(s) => (
                false,
                false,
                BinRec::NatLit(
                    nanoda_lib::parser::parse_nat_literal_bytes(&s)
                        .map_err(Error::Parse)?
                        .into_boxed_slice(),
                ),
            ),
            RawVal::StrLit(s) => (false, false, BinRec::StrLit(s.into_boxed_str())),
            RawVal::MData { expr, .. } => (false, false, BinRec::MData(expr)),
            RawVal::Let {
                name,
                ty,
                value,
                body,
                nondep,
            } => (
                false,
                false,
                BinRec::Let {
                    name,
                    ty,
                    value,
                    body,
                    nondep,
                },
            ),
            RawVal::Const { name, levels } => (
                false,
                false,
                BinRec::Const {
                    name,
                    levels: levels.into_boxed_slice(),
                },
            ),
            RawVal::App { fun, arg } => (false, false, BinRec::App { fun, arg }),
            RawVal::Pi {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => (
                false,
                false,
                BinRec::Pi {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                },
            ),
            RawVal::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => (
                false,
                false,
                BinRec::Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                },
            ),
            RawVal::Proj {
                type_name,
                idx,
                structure,
            } => (
                false,
                false,
                BinRec::Proj {
                    type_name,
                    idx,
                    structure,
                },
            ),
            RawVal::Sort(l) => (false, false, BinRec::Sort(l)),
            RawVal::BVar(i) => (false, false, BinRec::BVar(i)),
            RawVal::Axiom {
                name,
                uparams,
                ty,
                is_unsafe,
            } => (
                true,
                false,
                BinRec::Axiom {
                    name,
                    uparams: uparams.into_boxed_slice(),
                    ty,
                    is_unsafe,
                },
            ),
            RawVal::Thm {
                name,
                uparams,
                ty,
                value,
            } => (
                true,
                true,
                BinRec::Thm {
                    name,
                    uparams: uparams.into_boxed_slice(),
                    ty,
                    value,
                },
            ),
            RawVal::Defn {
                name,
                uparams,
                ty,
                value,
                hint,
                safety,
            } => (
                true,
                false,
                BinRec::Defn {
                    name,
                    uparams: uparams.into_boxed_slice(),
                    ty,
                    value,
                    hint,
                    safety,
                },
            ),
            RawVal::Opaque {
                name,
                uparams,
                ty,
                value,
                is_unsafe,
            } => (
                true,
                false,
                BinRec::Opaque {
                    name,
                    uparams: uparams.into_boxed_slice(),
                    ty,
                    value,
                    is_unsafe,
                },
            ),
            RawVal::Quot {
                name,
                uparams,
                ty,
                kind,
            } => (
                true,
                false,
                BinRec::Quot {
                    name,
                    uparams: uparams.into_boxed_slice(),
                    ty,
                    kind,
                },
            ),
            RawVal::Inductive {
                ind_vals,
                ctor_vals,
                rec_vals,
            } => (
                true,
                false,
                BinRec::Inductive(Box::new((ind_vals, ctor_vals, rec_vals))),
            ),
        };
        if is_decl {
            let first_name = rec.first_decl_name_id().unwrap_or(0);
            return Ok(ParsedRawLine::Decl {
                first_name,
                is_thm,
                raw: line,
                rec,
            });
        }
        let (tab, id) = match obj.i {
            Some(BackRef::In(i)) => (Tab::Name, u64::from(i)),
            Some(BackRef::Il(i)) => (Tab::Level, u64::from(i)),
            Some(BackRef::Ie(i)) => (Tab::Expr, u64::from(i)),
            None => return Err(Error::Parse(format!("unknown record on line {}", li + 1))),
        };
        let mut refs = Vec::new();
        rec.push_refs(false, &mut refs);
        Ok(ParsedRawLine::Table {
            tab,
            id,
            name_entry,
            refs,
            raw: line,
            rec,
        })
    };

    let body = &raw_lines[1..];
    let chunks = crate::par_chunks(body, 2048, 1, |base, slice| {
        let mut part = Vec::with_capacity(slice.len());
        for (offset, &line) in slice.iter().enumerate() {
            part.push(parse_one(1 + base + offset, line)?);
        }
        Ok::<_, Error>(part)
    });
    let mut parsed = Vec::with_capacity(body.len());
    for chunk in chunks {
        parsed.extend(chunk?);
    }
    Ok(RawParsedExport {
        meta_line,
        meta_bytes,
        lines: parsed,
    })
}

fn emit_remapped_ndjson_line(
    raw: &[u8],
    stub_thm: bool,
    map: &dyn Fn(Tab, u64) -> u64,
    out: &mut Vec<u8>,
) -> Result<(), Error> {
    let mut v: Value = serde_json::from_slice(raw).map_err(|e| Error::Parse(e.to_string()))?;
    if stub_thm {
        if let Some(b) = v.get_mut("thm") {
            let ty = b.get("type").cloned().unwrap_or(Value::Null);
            b["value"] = ty;
        }
    }
    remap_refs(&mut v, map);
    serde_json::to_writer(&mut *out, &v).map_err(|e| Error::Encoding(e.to_string()))?;
    out.push(b'\n');
    Ok(())
}

fn rewrite_parsed_with_binary(
    meta_line: &[u8],
    meta_bytes: &[u8],
    parsed: Vec<ParsedRawLine<'_>>,
    keep_key: &HashMap<Vec<u8>, bool>,
) -> Result<(Vec<u8>, Vec<u8>), Error> {
    enum IndexedLine<'a> {
        Table {
            tab: Tab,
            id: u64,
            raw: &'a [u8],
            rec: bin_slicer::BinRec,
        },
        KeptDecl {
            stub_thm: bool,
            raw: &'a [u8],
            rec: bin_slicer::BinRec,
        },
    }

    let total_lines = parsed.len() + 1;
    let mut names: HashMap<u64, (u64, NamePart)> = HashMap::new();
    let mut sparse_refs: [HashMap<u64, Refs>; 3] = Default::default();
    let mut max_id = [0u64; 3];
    let mut indexed = Vec::with_capacity(parsed.len());
    let mut ref_stack: Vec<(Tab, u64)> = Vec::new();

    for item in parsed {
        match item {
            ParsedRawLine::Table {
                tab,
                id,
                name_entry,
                refs,
                raw,
                rec,
            } => {
                if let Some((nid, entry)) = name_entry {
                    names.insert(nid, entry);
                }
                let ti = tab as usize;
                max_id[ti] = max_id[ti].max(id);
                sparse_refs[ti].insert(id, refs);
                indexed.push(IndexedLine::Table { tab, id, raw, rec });
            }
            ParsedRawLine::Decl {
                first_name,
                is_thm,
                raw,
                rec,
            } => {
                let key = json_key(&names, first_name);
                if let Some(&is_public) = keep_key.get(&key) {
                    let stub_thm = is_public && is_thm;
                    rec.push_refs(stub_thm, &mut ref_stack);
                    indexed.push(IndexedLine::KeptDecl { stub_thm, raw, rec });
                }
            }
        }
    }

    let cap_bound = (total_lines as u64).saturating_mul(4).saturating_add(64);
    let is_dense = max_id.iter().all(|&m| m <= cap_bound);
    let selection = if is_dense {
        let mut dense: [Vec<Refs>; 3] = Default::default();
        for ti in 0..3 {
            dense[ti].resize_with(max_id[ti] as usize + 1, Vec::new);
            for (id, r) in std::mem::take(&mut sparse_refs[ti]) {
                dense[ti][id as usize] = r;
            }
        }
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
        LeafSelection::Dense { live_bits, remap }
    } else {
        let mut live: [HashSet<u64>; 3] = Default::default();
        while let Some((t, id)) = ref_stack.pop() {
            if (t != Tab::Expr && id == 0) || !live[t as usize].insert(id) {
                continue;
            }
            if let Some(r) = sparse_refs[t as usize].get(&id) {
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
        LeafSelection::Sparse { live, maps }
    };

    let mut live_items: Vec<(&[u8], bool, &bin_slicer::BinRec)> = Vec::new();
    match &selection {
        LeafSelection::Dense { live_bits, .. } => {
            for item in &indexed {
                match item {
                    IndexedLine::KeptDecl { stub_thm, raw, rec } => {
                        live_items.push((*raw, *stub_thm, rec));
                    }
                    IndexedLine::Table { tab, id, raw, rec } => {
                        let ti = *tab as usize;
                        let idx = *id as usize;
                        if idx < live_bits[ti].len() && live_bits[ti][idx] {
                            live_items.push((*raw, false, rec));
                        }
                    }
                }
            }
        }
        LeafSelection::Sparse { live, .. } => {
            for item in &indexed {
                match item {
                    IndexedLine::KeptDecl { stub_thm, raw, rec } => {
                        live_items.push((*raw, *stub_thm, rec));
                    }
                    IndexedLine::Table { tab, id, raw, rec } => {
                        if live[*tab as usize].contains(id) {
                            live_items.push((*raw, false, rec));
                        }
                    }
                }
            }
        }
    }

    let mut export_bin = Vec::with_capacity(meta_bytes.len() + live_items.len() * 8);
    export_bin.extend_from_slice(meta_bytes);
    match &selection {
        LeafSelection::Dense { remap, .. } => {
            let map = |t: Tab, i: u64| -> u64 { remap[t as usize][i as usize] };
            for &(_, stub_thm, rec) in &live_items {
                rec.encode_mapped(stub_thm, &map, &mut export_bin);
            }
        }
        LeafSelection::Sparse { maps, .. } => {
            let map = |t: Tab, i: u64| -> u64 {
                *maps[t as usize]
                    .get(&i)
                    .expect("reference to a live record")
            };
            for &(_, stub_thm, rec) in &live_items {
                rec.encode_mapped(stub_thm, &map, &mut export_bin);
            }
        }
    }

    let ndjson_parts =
        crate::par_chunks(&live_items, 2048, 1, |_, slice| -> Result<Vec<u8>, Error> {
            let cap: usize = slice.iter().map(|(raw, _, _)| raw.len() + 2).sum();
            let mut buf = Vec::with_capacity(cap);
            match &selection {
                LeafSelection::Dense { remap, .. } => {
                    let map = |t: Tab, i: u64| -> u64 { remap[t as usize][i as usize] };
                    for &(raw, stub_thm, _) in slice {
                        emit_remapped_ndjson_line(raw, stub_thm, &map, &mut buf)?;
                    }
                }
                LeafSelection::Sparse { maps, .. } => {
                    let map = |t: Tab, i: u64| -> u64 {
                        *maps[t as usize]
                            .get(&i)
                            .expect("reference to a live record")
                    };
                    for &(raw, stub_thm, _) in slice {
                        emit_remapped_ndjson_line(raw, stub_thm, &map, &mut buf)?;
                    }
                }
            }
            Ok(buf)
        });
    let total_ndjson: usize = meta_line.len() + 1 + live_items.len() * 32;
    let mut export_ndjson = Vec::with_capacity(total_ndjson);
    export_ndjson.extend_from_slice(meta_line);
    export_ndjson.push(b'\n');
    for part in ndjson_parts {
        export_ndjson.extend_from_slice(&part?);
    }

    Ok((export_ndjson, export_bin))
}

fn encode_raw_if_sequential(raw: &RawParsedExport<'_>) -> Option<Vec<u8>> {
    let mut next_id = [1u64, 1u64, 0u64];
    for item in &raw.lines {
        if let ParsedRawLine::Table { tab, id, .. } = item {
            let ti = *tab as usize;
            if *id != next_id[ti] {
                return None;
            }
            next_id[ti] += 1;
        }
    }
    let mut bin = Vec::with_capacity(raw.meta_bytes.len() + raw.lines.len() * 8);
    bin.extend_from_slice(&raw.meta_bytes);
    let id_map = |_: Tab, i: u64| i;
    for item in &raw.lines {
        match item {
            ParsedRawLine::Table { rec, .. } | ParsedRawLine::Decl { rec, .. } => {
                rec.encode_mapped(false, &id_map, &mut bin);
            }
        }
    }
    Some(bin)
}

impl<'a> LeafSlicer<'a> {
    /// Parse and index `guest_export` once for repeated [`Self::slice_leaf_binary`] and
    /// [`Self::prune_leaf`] calls.
    pub fn new(guest_export: &'a [u8], tree: &'a PublicEnvTree) -> Result<Self, Error> {
        let raw = parse_raw_export_parallel(guest_export)?;
        let ef = match encode_raw_if_sequential(&raw).and_then(|bin| {
            crate::canon::parse_export_binary(&bin)
                .ok()
                .map(|(ef, _)| ef)
        }) {
            Some(ef) => ef,
            None => parse_safe_ndjson_fast(guest_export)?,
        };
        let a = Analysis::new_host_with_tree(&ef, Some(tree))?;
        drop(ef);
        let RawParsedExport {
            meta_line,
            meta_bytes,
            lines: parsed_lines,
        } = raw;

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

        let raw_line_count = parsed_lines.len() + 1;
        let mut names: HashMap<u64, (u64, NamePart)> = HashMap::new();
        let mut sparse_refs: [HashMap<u64, Refs>; 3] = Default::default();
        let mut max_id = [0u64; 3];
        let mut lines = Vec::with_capacity(parsed_lines.len());

        for item in parsed_lines {
            match item {
                ParsedRawLine::Table {
                    tab,
                    id,
                    name_entry,
                    refs,
                    raw,
                    rec,
                } => {
                    if let Some((nid, entry)) = name_entry {
                        names.insert(nid, entry);
                    }
                    let ti = tab as usize;
                    max_id[ti] = max_id[ti].max(id);
                    sparse_refs[ti].insert(id, refs);
                    lines.push(SlicerLine::Table { tab, id, raw, rec });
                }
                ParsedRawLine::Decl {
                    first_name,
                    is_thm,
                    raw,
                    rec,
                } => {
                    let key = json_key(&names, first_name);
                    let unit = key_to_unit.get(key.as_slice()).copied();
                    lines.push(SlicerLine::Decl {
                        unit,
                        is_thm,
                        raw,
                        rec,
                    });
                }
            }
        }

        let cap_bound = (raw_line_count as u64).saturating_mul(4).saturating_add(64);
        let is_dense = max_id.iter().all(|&m| m <= cap_bound);
        let dense_refs = if is_dense {
            let mut dense: [Vec<Refs>; 3] = Default::default();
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
            meta_bytes,
            lines,
            dense_refs,
            sparse_refs,
        })
    }

    /// Borrow the already-computed [`Analysis`] of `guest_export`.
    pub fn analysis(&self) -> &Analysis {
        &self.a
    }

    /// The private units of `guest_export` in checked order, without re-parsing or re-analysing.
    pub fn private_units(&self) -> Vec<PrivateUnit> {
        self.private
            .iter()
            .map(|&u| {
                let (s, e, _) = self.a.units[u];
                PrivateUnit {
                    names: self.a.names[s..e].to_vec(),
                    keys: self.a.keys[s..e].to_vec(),
                }
            })
            .collect()
    }

    fn select_for_leaf(
        &self,
        units: &std::ops::Range<usize>,
        wanted: Option<&HashSet<Vec<u8>>>,
    ) -> Result<(Vec<bool>, LeafSelection), Error> {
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
                is_thm,
                rec,
                ..
            } = item
            {
                if keep[*u] {
                    rec.push_refs(*is_thm && !established(*u), &mut ref_stack);
                }
            }
        }

        let selection = if let Some(dense) = &self.dense_refs {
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
            LeafSelection::Dense { live_bits, remap }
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
            LeafSelection::Sparse { live, maps }
        };

        Ok((keep, selection))
    }

    fn build_witness(
        &self,
        keep: &[bool],
        units: &std::ops::Range<usize>,
    ) -> Result<LeafWitness, Error> {
        let established = |u: usize| !self.public[u] && units.contains(&self.rank[u]);
        let kept_units: Vec<usize> = (0..self.a.units.len()).filter(|&u| keep[u]).collect();
        let build_chunk = |slice: &[usize]| -> Result<LeafWitness, Error> {
            let mut part = LeafWitness {
                leaf_count: self.tree.len(),
                ..Default::default()
            };
            for &u in slice {
                let (s, e, _) = self.a.units[u];
                let is_pub = self.public[u];
                let is_est = established(u);
                for i in s..e {
                    let k = &self.a.keys[i];
                    if is_pub {
                        part.public
                            .push((k.clone(), self.tree.membership(k).unwrap()));
                    } else if !is_est {
                        part.assumed.push(k.clone());
                    } else {
                        let p = self.tree.non_membership(k).ok_or_else(|| {
                            Error::Witness(format!(
                                "private declaration {} reuses a public name",
                                self.a.names[i]
                            ))
                        })?;
                        part.established.push((k.clone(), p));
                    }
                }
            }
            Ok(part)
        };
        if kept_units.len() <= 256 || crate::host_threads() <= 1 {
            return build_chunk(&kept_units);
        }
        let parts = crate::par_chunks(&kept_units, 256, 1, |_, slice| build_chunk(slice));
        let mut witness = LeafWitness {
            leaf_count: self.tree.len(),
            ..Default::default()
        };
        for part in parts {
            let part = part?;
            witness.public.extend(part.public);
            witness.assumed.extend(part.assumed);
            witness.established.extend(part.established);
        }
        Ok(witness)
    }

    /// Build the binary (`NDBX\x01`) export, [`LeafWitness`], and leaf declaration names directly
    /// without NDJSON formatting or re-parsing.
    ///
    /// Byte-for-byte identical to `crate::encode_export(&self.prune_leaf(units, wanted)?.export)?`.
    pub fn slice_leaf_binary(
        &self,
        units: std::ops::Range<usize>,
        wanted: Option<&HashSet<Vec<u8>>>,
    ) -> Result<LeafSlicedBinary, Error> {
        let (keep, selection) = self.select_for_leaf(&units, wanted)?;
        let established = |u: usize| !self.public[u] && units.contains(&self.rank[u]);

        let mut out = Vec::with_capacity(self.meta_bytes.len() + 4096);
        out.extend_from_slice(&self.meta_bytes);
        let mut decl_names = Vec::new();

        match &selection {
            LeafSelection::Dense { live_bits, remap } => {
                let map = |t: Tab, i: u64| -> u64 { remap[t as usize][i as usize] };
                for item in &self.lines {
                    match item {
                        SlicerLine::Decl {
                            unit: Some(u),
                            is_thm,
                            rec,
                            ..
                        } if keep[*u] => {
                            rec.encode_mapped(*is_thm && !established(*u), &map, &mut out);
                            let (s, e, _) = self.a.units[*u];
                            decl_names.extend_from_slice(&self.a.names[s..e]);
                        }
                        SlicerLine::Decl { .. } => {}
                        SlicerLine::Table { tab, id, rec, .. } => {
                            let ti = *tab as usize;
                            let idx = *id as usize;
                            if idx < live_bits[ti].len() && live_bits[ti][idx] {
                                rec.encode_mapped(false, &map, &mut out);
                            }
                        }
                    }
                }
            }
            LeafSelection::Sparse { live, maps } => {
                let map = |t: Tab, i: u64| -> u64 {
                    *maps[t as usize]
                        .get(&i)
                        .expect("reference to a live record")
                };
                for item in &self.lines {
                    match item {
                        SlicerLine::Decl {
                            unit: Some(u),
                            is_thm,
                            rec,
                            ..
                        } if keep[*u] => {
                            rec.encode_mapped(*is_thm && !established(*u), &map, &mut out);
                            let (s, e, _) = self.a.units[*u];
                            decl_names.extend_from_slice(&self.a.names[s..e]);
                        }
                        SlicerLine::Decl { .. } => {}
                        SlicerLine::Table { tab, id, rec, .. } => {
                            if live[*tab as usize].contains(id) {
                                rec.encode_mapped(false, &map, &mut out);
                            }
                        }
                    }
                }
            }
        }

        let witness = self.build_witness(&keep, &units)?;
        Ok(LeafSlicedBinary {
            export_bin: out,
            witness,
            decl_names,
        })
    }

    /// Build the [`LeafPruned`] NDJSON export and witness for `units` (with optional `wanted`
    /// filter), producing byte-for-byte identical output to [`prune_for_leaf`] /
    /// [`prune_for_leaf_keeping`].
    pub fn prune_leaf(
        &self,
        units: std::ops::Range<usize>,
        wanted: Option<&HashSet<Vec<u8>>>,
    ) -> Result<LeafPruned, Error> {
        let (keep, selection) = self.select_for_leaf(&units, wanted)?;
        let established = |u: usize| !self.public[u] && units.contains(&self.rank[u]);

        let mut out = Vec::new();
        out.extend_from_slice(self.meta_line);
        out.push(b'\n');

        let emit_line = |raw: &[u8],
                         stub_thm: bool,
                         map: &dyn Fn(Tab, u64) -> u64,
                         out: &mut Vec<u8>|
         -> Result<(), Error> {
            let mut v: Value =
                serde_json::from_slice(raw).map_err(|e| Error::Parse(e.to_string()))?;
            if stub_thm {
                if let Some(b) = v.get_mut("thm") {
                    let ty = b.get("type").cloned().unwrap_or(Value::Null);
                    b["value"] = ty;
                }
            }
            remap_refs(&mut v, map);
            serde_json::to_writer(&mut *out, &v).map_err(|e| Error::Encoding(e.to_string()))?;
            out.push(b'\n');
            Ok(())
        };

        match &selection {
            LeafSelection::Dense { live_bits, remap } => {
                let map = |t: Tab, i: u64| -> u64 { remap[t as usize][i as usize] };
                for item in &self.lines {
                    match item {
                        SlicerLine::Decl {
                            unit: Some(u),
                            is_thm,
                            raw,
                            ..
                        } if keep[*u] => {
                            emit_line(raw, *is_thm && !established(*u), &map, &mut out)?;
                        }
                        SlicerLine::Decl { .. } => {}
                        SlicerLine::Table { tab, id, raw, .. } => {
                            let ti = *tab as usize;
                            let idx = *id as usize;
                            if idx < live_bits[ti].len() && live_bits[ti][idx] {
                                emit_line(raw, false, &map, &mut out)?;
                            }
                        }
                    }
                }
            }
            LeafSelection::Sparse { live, maps } => {
                let map = |t: Tab, i: u64| -> u64 {
                    *maps[t as usize]
                        .get(&i)
                        .expect("reference to a live record")
                };
                for item in &self.lines {
                    match item {
                        SlicerLine::Decl {
                            unit: Some(u),
                            is_thm,
                            raw,
                            ..
                        } if keep[*u] => {
                            emit_line(raw, *is_thm && !established(*u), &map, &mut out)?;
                        }
                        SlicerLine::Decl { .. } => {}
                        SlicerLine::Table { tab, id, raw, .. } => {
                            if live[*tab as usize].contains(id) {
                                emit_line(raw, false, &map, &mut out)?;
                            }
                        }
                    }
                }
            }
        }

        let witness = self.build_witness(&keep, &units)?;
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
            "mdata" => pushr(out, Tab::Expr, b.get("expr")),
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
            "mdata" => {
                if let Some(expr) = b.get_mut("expr") {
                    set(expr, Tab::Expr);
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
