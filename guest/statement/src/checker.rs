//! The guest's checking procedure, also run natively by the host as a fast-failing precheck.
//!
//! A unit (one declaration, or a whole inductive block) is loaded without type checking in two
//! cases only. It is public: every member name verifies against the public root with the unit
//! digest computed here and `axioms_ok`. Or, in a leaf, it is assumed: the leaf commits its
//! name and unit digest, and the aggregator accepts the leaf only if an earlier leaf
//! type-checked a unit of that name and digest (`split::Walk`). Everything else is
//! type-checked by nanoda on the calling thread, in export order. Type errors panic inside
//! nanoda; policy and witness errors return `Err`.
//!
//! [`check_export_binary`] is the default guest's check of a whole export. Beside it the check is
//! also written as a sequence of steps,
//! each once: [`load`], [`classify`] (one [`Class`] per declaration, from the witness),
//! [`check_rules`] and [`check_declarations`]. [`check_unsplit`] makes the single run of them,
//! for the host. [`check_leaf`] checks one segment of the private declarations of a proof that
//! is proved in several parts: its export may also hold declarations it only assumes, and it
//! returns the record a leaf commits (see [`split`](crate::split)).

use nanoda_lib::{
    env::Declar,
    expr::Expr,
    level::Level,
    util::{ExportFile, ExprPtr, NamePtr},
};

#[cfg(feature = "host")]
use crate::canon::{encode_export, parse_export};
#[cfg(feature = "host")]
use crate::merkle::PublicEnvTree;
use crate::{
    axiom_whitelist_digest,
    canon::{name_key_of_str, parse_export_binary, Analysis, GuestDigests, GuestIndex, Kind},
    checker_id,
    merkle::{
        verify_membership, verify_membership_raw, verify_non_membership,
        verify_non_membership_raw_cached, MembershipProof, NeighborCache, NonMembershipProof,
        RawNeighbor,
    },
    split::{
        list_digest, split_context, LeafRecord, LeafWitness, ListEntry, ListHasher, ListKind,
        TargetReport, LEAF_WITNESS_MAGIC,
    },
    DetMap, DetSet, Digest32, Error, GuestRequest, PublicStatement, PublicWitness, Reader,
    FORMAT_VERSION, KERNEL_NAMES, LEAN_EXPORT_FORMAT, NEVER_ADMITTED, WITNESS_MAGIC,
};

/// Build the witness the guest needs (host side). A unit is public when every member name is in
/// the tree with this unit's digest and a clean axiom closure; otherwise all its names must be
/// absent from the tree.
#[cfg(feature = "host")]
pub fn build_witness(tree: &PublicEnvTree, export_ndjson: &[u8]) -> Result<PublicWitness, Error> {
    let ef = parse_export(export_ndjson)?;
    let a = Analysis::new(&ef)?;
    let mut w = PublicWitness {
        leaf_count: tree.len(),
        ..Default::default()
    };
    for &(s, e, digest) in &a.units {
        let public = (s..e).all(|i| {
            tree.get(&a.keys[i])
                .is_some_and(|l| l.digest == digest && l.axioms_ok)
        });
        for i in s..e {
            let k = &a.keys[i];
            if public {
                w.public.push((k.clone(), tree.membership(k).unwrap()));
            } else {
                let p = tree.non_membership(k).ok_or_else(|| {
                    Error::Witness(format!(
                        "private declaration {} reuses a public name",
                        a.names[i]
                    ))
                })?;
                w.private.push((k.clone(), p));
            }
        }
    }
    Ok(w)
}

/// Build the witness a leaf needs (host side), for a leaf export in which the private names in
/// `assumed` are assumed and every other private name is established. Public units are found
/// as in [`build_witness`].
#[cfg(feature = "host")]
pub fn build_leaf_witness(
    tree: &PublicEnvTree,
    export_ndjson: &[u8],
    assumed: &std::collections::HashSet<Vec<u8>>,
) -> Result<LeafWitness, Error> {
    let ef = parse_export(export_ndjson)?;
    let a = Analysis::new(&ef)?;
    let mut w = LeafWitness {
        leaf_count: tree.len(),
        ..Default::default()
    };
    for &(s, e, digest) in &a.units {
        let public = (s..e).all(|i| {
            tree.get(&a.keys[i])
                .is_some_and(|l| l.digest == digest && l.axioms_ok)
        });
        for i in s..e {
            let k = &a.keys[i];
            if public {
                w.public.push((k.clone(), tree.membership(k).unwrap()));
            } else if assumed.contains(k) {
                w.assumed.push(k.clone());
            } else {
                let p = tree.non_membership(k).ok_or_else(|| {
                    Error::Witness(format!(
                        "private declaration {} reuses a public name",
                        a.names[i]
                    ))
                })?;
                w.established.push((k.clone(), p));
            }
        }
    }
    Ok(w)
}

/// [`check_export_binary`] on the binary encoding of an NDJSON export.
#[cfg(feature = "host")]
pub fn check_export(
    request: &GuestRequest,
    export_ndjson: &[u8],
    witness: &PublicWitness,
) -> Result<PublicStatement, Error> {
    check_export_binary(request, &encode_export(export_ndjson)?, witness)
}

/// Check a binary export against the request and decoded witness; on success, the statement to
/// commit. Uses on-demand canonical digests so private proofs and unreachable private definitions
/// are not SHA-256 hashed.
pub fn check_export_binary(
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &PublicWitness,
) -> Result<PublicStatement, Error> {
    let (ef, format) = parse_export_binary(export_bin)?;
    check_parsed_export_with_witness(request, ef, &format, |root, index, digests| {
        verify_decoded_witness(root, witness, index, digests)
    })
}

/// Check a binary export against the request and raw `PLW\x01` witness bytes without allocating a
/// `PublicWitness`.
pub fn check_export_binary_raw_witness(
    request: &GuestRequest,
    export_bin: &[u8],
    witness_raw: Vec<u8>,
) -> Result<PublicStatement, Error> {
    let (ef, format) = parse_export_binary(export_bin)?;
    check_parsed_export_raw_witness(request, ef, &format, witness_raw)
}

/// Guest entry point after `parse_export_binary` has finished and the raw export buffer has
/// already been dropped. Stream-verifies `witness_raw` in zero-copy fashion, drops `witness_raw`
/// and all digest/index state before `nanoda_lib` type-checking begins, and commits the resulting
/// `PublicStatement`.
pub fn check_parsed_export_raw_witness(
    request: &GuestRequest,
    ef: ExportFile<'static>,
    format: &str,
    witness_raw: Vec<u8>,
) -> Result<PublicStatement, Error> {
    let mut opt_witness = Some(witness_raw);
    check_parsed_export_with_witness(request, ef, format, |root, index, digests| {
        let raw = opt_witness.take().unwrap();
        let res = verify_raw_witness(root, &raw, index, digests);
        drop(raw);
        res
    })
}

fn check_parsed_export_with_witness<F>(
    request: &GuestRequest,
    mut ef: ExportFile<'static>,
    format: &str,
    verify_witness: F,
) -> Result<PublicStatement, Error>
where
    F: FnOnce(
        &Digest32,
        &GuestIndex,
        &mut GuestDigests<'_, '_, 'static>,
    ) -> Result<Vec<bool>, Error>,
{
    if format != LEAN_EXPORT_FORMAT {
        return Err(Error::Policy("unsupported export format".into()));
    }

    let (public, statement_digest) =
        ef.with_ctx(|ctx| -> Result<(Vec<bool>, Digest32), Error> {
            let index = GuestIndex::new(&ef, ctx)?;
            let mut digests = GuestDigests::new(&ef, &index, ctx);
            let public = verify_witness(&request.public_env_root, &index, &mut digests)?;

            // Axioms and Quot come only from the public environment; public axioms must be whitelisted.
            if request
                .axiom_whitelist
                .iter()
                .any(|w| w.name == NEVER_ADMITTED)
            {
                return Err(Error::Policy("sorryAx in the whitelist".into()));
            }
            let never = name_key_of_str(NEVER_ADMITTED);
            for i in 0..index.len() {
                match index.kinds[i] {
                    Kind::Axiom if !public[i] => return Err(Error::Policy("private axiom".into())),
                    Kind::Axiom => {
                        let d = digests.decl_digest(i)?;
                        let ok = index.key(i) != never
                            && request.axiom_whitelist.iter().any(|w| w.digest == d);
                        if !ok {
                            return Err(Error::Policy("axiom outside the whitelist".into()));
                        }
                    }
                    Kind::Quot if !public[i] => {
                        return Err(Error::Policy("private Quot declaration".into()))
                    }
                    _ => {}
                }
            }
            // Names the kernel treats specially may only come from the public environment.
            for s in KERNEL_NAMES {
                if let Some(i) = index.find_key(&name_key_of_str(s)) {
                    if !public[i] {
                        return Err(Error::Policy(
                            "a kernel-special name is declared privately".into(),
                        ));
                    }
                }
            }

            // Hold private inductive blocks to what Lean's kernel requires of a block as written.
            check_block_staging_ranges(
                &ef,
                &index.kinds,
                index.units.iter().map(|&(s, e)| (s as usize, e as usize)),
                &public,
            )?;

            // Target: a private theorem, type-checked; its digest is computed before anything changes.
            let t = index
                .find_key(&name_key_of_str(&request.target))
                .ok_or_else(|| Error::Policy("target not found".into()))?;
            if index.kinds[t] != Kind::Theorem || public[t] {
                return Err(Error::Policy("target must be a private theorem".into()));
            }
            let statement_digest = digests.statement_digest(t)?;
            Ok((public, statement_digest))
        })?;

    // A public theorem's leaf binds its type, not its proof, and nanoda unfolds theorem values:
    // the prover's proof body is never used. Trusted theorems enter as axioms of the same type.
    for (i, &is_pub) in public.iter().enumerate() {
        if is_pub {
            let (_, d) = ef.declars.get_index_mut(i).unwrap();
            if let Declar::Theorem { info, .. } = d {
                *d = Declar::Axiom { info: *info };
            }
        }
    }

    // Type-check every private declaration in export order (an inductive checks its block),
    // reusing one checking workspace across declarations.
    let mut ws = ef.new_workspace();
    for (i, &is_pub) in public.iter().enumerate() {
        if !is_pub {
            ef.check_declar_at(i, &mut ws);
        }
    }

    Ok(PublicStatement {
        format_version: FORMAT_VERSION,
        checker_id: checker_id(),
        lean_export_format: LEAN_EXPORT_FORMAT.to_string(),
        target: request.target.clone(),
        statement_digest,
        public_env_root: request.public_env_root,
        axiom_whitelist_digest: axiom_whitelist_digest(&request.axiom_whitelist),
    })
}

fn verify_decoded_witness(
    root: &Digest32,
    witness: &PublicWitness,
    index: &GuestIndex,
    digests: &mut GuestDigests<'_, '_, 'static>,
) -> Result<Vec<bool>, Error> {
    let n = witness.leaf_count;
    let mut pub_proofs: DetMap<&[u8], _> = DetMap::default();
    for (k, p) in &witness.public {
        if pub_proofs.insert(k.as_slice(), p).is_some() {
            return Err(Error::Witness("duplicate public entry".into()));
        }
    }
    let mut priv_proofs: DetMap<&[u8], _> = DetMap::default();
    for (k, p) in &witness.private {
        if priv_proofs.insert(k.as_slice(), p).is_some() {
            return Err(Error::Witness("duplicate private entry".into()));
        }
    }
    let mut public = vec![false; index.len()];
    for (u, &(s, e)) in index.units.iter().enumerate() {
        let (s, e) = (s as usize, e as usize);
        let claimed_public = pub_proofs.contains_key(index.key(s));
        let digest = if claimed_public {
            Some(digests.unit_digest(u)?)
        } else {
            None
        };
        for (i, is_public) in (s..e).zip(&mut public[s..e]) {
            let k = index.key(i);
            if let Some(ref digest) = digest {
                let p = pub_proofs
                    .remove(k)
                    .ok_or_else(|| Error::Witness("unit is partly public".into()))?;
                if !verify_membership(root, n, k, digest, true, p) {
                    return Err(Error::Witness(
                        "a unit claimed public is not a loadable public unit".into(),
                    ));
                }
                *is_public = true;
            } else {
                let p = priv_proofs
                    .remove(k)
                    .ok_or_else(|| Error::Witness("missing witness entry".into()))?;
                if !verify_non_membership(root, n, k, p) {
                    return Err(Error::Witness(
                        "a private declaration's name is in the public environment".into(),
                    ));
                }
            }
        }
    }
    if !pub_proofs.is_empty() || !priv_proofs.is_empty() {
        return Err(Error::Witness("unused witness entries".into()));
    }
    Ok(public)
}

const SEEN_PUB: u8 = 1;
const SEEN_PRIV: u8 = 2;

fn read_count(r: &mut Reader<'_>) -> Result<usize, Error> {
    let n = r.u32()? as usize;
    if n > r.b.len() - r.pos {
        return Err(Error::Decode("witness: count past end".into()));
    }
    Ok(n)
}

fn read_raw_path<'a>(r: &mut Reader<'a>) -> Result<(u64, usize, &'a [u8]), Error> {
    let index = r.u64()?;
    let n = read_count(r)?;
    let bytes_len = n
        .checked_mul(32)
        .ok_or_else(|| Error::Decode("truncated".into()))?;
    let siblings_bytes = r.take(bytes_len)?;
    Ok((index, n, siblings_bytes))
}

fn read_raw_neighbor<'a>(r: &mut Reader<'a>) -> Result<Option<(RawNeighbor<'a>, &'a [u8])>, Error> {
    if !r.flag()? {
        return Ok(None);
    }
    let start = r.pos;
    let key = r.byte_slice()?;
    let digest = r.digest_ref()?;
    let axioms_ok = r.flag()?;
    let (index, siblings_count, siblings_bytes) = read_raw_path(r)?;
    let raw = &r.b[start..r.pos];
    Ok(Some((
        RawNeighbor {
            key,
            digest,
            axioms_ok,
            index,
            siblings_count,
            siblings_bytes,
        },
        raw,
    )))
}

fn verify_raw_witness(
    root: &Digest32,
    witness_raw: &[u8],
    index: &GuestIndex,
    digests: &mut GuestDigests<'_, '_, 'static>,
) -> Result<Vec<bool>, Error> {
    let mut r = Reader {
        b: witness_raw,
        pos: 0,
    };
    if r.take(4)? != WITNESS_MAGIC {
        return Err(Error::Decode("witness: bad magic".into()));
    }
    let leaf_count = r.u64()?;
    let pub_count = read_count(&mut r)?;

    let num_decls = index.len();
    let mut seen = vec![0u8; num_decls];
    let mut pub_pos = vec![0u32; num_decls];
    let mut priv_pos = vec![0u32; num_decls];
    let mut extra_pub: DetSet<&[u8]> = DetSet::default();
    let mut extra_priv: DetSet<&[u8]> = DetSet::default();
    let mut dup_pub = false;
    let mut dup_priv = false;

    for _ in 0..pub_count {
        let k = r.byte_slice()?;
        let proof_start = r.pos;
        let _ = read_raw_path(&mut r)?;
        if let Some(i) = index.find_key(k) {
            if (seen[i] & SEEN_PUB) != 0 {
                dup_pub = true;
            } else {
                seen[i] |= SEEN_PUB;
                pub_pos[i] = u32::try_from(proof_start)
                    .map_err(|_| Error::Decode("witness: offset overflow".into()))?;
            }
        } else if !extra_pub.insert(k) {
            dup_pub = true;
        }
    }

    let priv_count = read_count(&mut r)?;
    for _ in 0..priv_count {
        let k = r.byte_slice()?;
        let proof_start = r.pos;
        let _ = read_raw_neighbor(&mut r)?;
        let _ = read_raw_neighbor(&mut r)?;
        if let Some(i) = index.find_key(k) {
            if (seen[i] & SEEN_PRIV) != 0 {
                dup_priv = true;
            } else {
                seen[i] |= SEEN_PRIV;
                priv_pos[i] = u32::try_from(proof_start)
                    .map_err(|_| Error::Decode("witness: offset overflow".into()))?;
            }
        } else if !extra_priv.insert(k) {
            dup_priv = true;
        }
    }

    if r.pos != witness_raw.len() {
        return Err(Error::Decode("witness: trailing bytes".into()));
    }
    if dup_pub {
        return Err(Error::Witness("duplicate public entry".into()));
    }
    if dup_priv {
        return Err(Error::Witness("duplicate private entry".into()));
    }

    let mut public = vec![false; num_decls];
    let mut used_pub = 0usize;
    let mut used_priv = 0usize;
    let mut neighbor_cache = NeighborCache::new();

    for (u, &(s_u32, e_u32)) in index.units.iter().enumerate() {
        let (s, e) = (s_u32 as usize, e_u32 as usize);
        let claimed_public = (seen[s] & SEEN_PUB) != 0;
        if claimed_public {
            let digest = digests.unit_digest(u)?;
            for i in s..e {
                if (seen[i] & SEEN_PUB) == 0 {
                    return Err(Error::Witness("unit is partly public".into()));
                }
                let mut pr = Reader {
                    b: witness_raw,
                    pos: pub_pos[i] as usize,
                };
                let (idx, sib_cnt, sib_bytes) = read_raw_path(&mut pr)?;
                if !verify_membership_raw(
                    root,
                    leaf_count,
                    index.key(i),
                    &digest,
                    true,
                    idx,
                    sib_cnt,
                    sib_bytes,
                ) {
                    return Err(Error::Witness(
                        "a unit claimed public is not a loadable public unit".into(),
                    ));
                }
                public[i] = true;
                used_pub += 1;
            }
        } else {
            for i in s..e {
                if (seen[i] & SEEN_PRIV) == 0 {
                    return Err(Error::Witness("missing witness entry".into()));
                }
                let mut pr = Reader {
                    b: witness_raw,
                    pos: priv_pos[i] as usize,
                };
                let left = read_raw_neighbor(&mut pr)?;
                let right = read_raw_neighbor(&mut pr)?;
                if !verify_non_membership_raw_cached(
                    root,
                    leaf_count,
                    index.key(i),
                    left,
                    right,
                    &mut neighbor_cache,
                ) {
                    return Err(Error::Witness(
                        "a private declaration's name is in the public environment".into(),
                    ));
                }
                used_priv += 1;
            }
        }
    }

    if used_pub != pub_count
        || used_priv != priv_count
        || !extra_pub.is_empty()
        || !extra_priv.is_empty()
    {
        return Err(Error::Witness("unused witness entries".into()));
    }

    Ok(public)
}

const SEEN_ASSUMED: u8 = 2;
const SEEN_EST: u8 = 4;

fn verify_raw_leaf_witness(
    root: &Digest32,
    witness_raw: &[u8],
    index: &GuestIndex,
    digests: &mut GuestDigests<'_, '_, 'static>,
) -> Result<Vec<Class>, Error> {
    let mut r = Reader {
        b: witness_raw,
        pos: 0,
    };
    if r.take(4)? != LEAF_WITNESS_MAGIC {
        return Err(Error::Decode("leaf witness: bad magic".into()));
    }
    let leaf_count = r.u64()?;
    let pub_count = read_count(&mut r)?;

    let num_decls = index.len();
    let mut seen = vec![0u8; num_decls];
    let mut pub_pos = vec![0u32; num_decls];
    let mut est_pos = vec![0u32; num_decls];
    let mut extra_pub: DetSet<&[u8]> = DetSet::default();
    let mut extra_assumed: DetSet<&[u8]> = DetSet::default();
    let mut extra_est: DetSet<&[u8]> = DetSet::default();
    let mut dup_pub = false;
    let mut dup_assumed = false;
    let mut dup_est = false;

    for _ in 0..pub_count {
        let k = r.byte_slice()?;
        let proof_start = r.pos;
        let _ = read_raw_path(&mut r)?;
        if let Some(i) = index.find_key(k) {
            if (seen[i] & SEEN_PUB) != 0 {
                dup_pub = true;
            } else {
                seen[i] |= SEEN_PUB;
                pub_pos[i] = u32::try_from(proof_start)
                    .map_err(|_| Error::Decode("leaf witness: offset overflow".into()))?;
            }
        } else if !extra_pub.insert(k) {
            dup_pub = true;
        }
    }

    let assumed_count = read_count(&mut r)?;
    for _ in 0..assumed_count {
        let k = r.byte_slice()?;
        if let Some(i) = index.find_key(k) {
            if (seen[i] & SEEN_ASSUMED) != 0 {
                dup_assumed = true;
            } else {
                seen[i] |= SEEN_ASSUMED;
            }
        } else if !extra_assumed.insert(k) {
            dup_assumed = true;
        }
    }

    let est_count = read_count(&mut r)?;
    for _ in 0..est_count {
        let k = r.byte_slice()?;
        let proof_start = r.pos;
        let _ = read_raw_neighbor(&mut r)?;
        let _ = read_raw_neighbor(&mut r)?;
        if let Some(i) = index.find_key(k) {
            if (seen[i] & SEEN_EST) != 0 {
                dup_est = true;
            } else {
                seen[i] |= SEEN_EST;
                est_pos[i] = u32::try_from(proof_start)
                    .map_err(|_| Error::Decode("leaf witness: offset overflow".into()))?;
            }
        } else if !extra_est.insert(k) {
            dup_est = true;
        }
    }

    if r.pos != witness_raw.len() {
        return Err(Error::Decode("leaf witness: trailing bytes".into()));
    }
    if dup_pub {
        return Err(Error::Witness("duplicate public entry".into()));
    }
    if dup_assumed {
        return Err(Error::Witness("duplicate assumed entry".into()));
    }
    if dup_est {
        return Err(Error::Witness("duplicate established entry".into()));
    }

    let mut class = vec![Class::Established; num_decls];
    let mut used_pub = 0usize;
    let mut used_assumed = 0usize;
    let mut used_est = 0usize;
    let mut neighbor_cache = NeighborCache::new();

    for (u, &(s_u32, e_u32)) in index.units.iter().enumerate() {
        let (s, e) = (s_u32 as usize, e_u32 as usize);
        if (seen[s] & SEEN_PUB) != 0 {
            let digest = digests.unit_digest(u)?;
            for i in s..e {
                if (seen[i] & SEEN_PUB) == 0 {
                    return Err(Error::Witness("unit is partly public".into()));
                }
                let mut pr = Reader {
                    b: witness_raw,
                    pos: pub_pos[i] as usize,
                };
                let (idx, sib_cnt, sib_bytes) = read_raw_path(&mut pr)?;
                if !verify_membership_raw(
                    root,
                    leaf_count,
                    index.key(i),
                    &digest,
                    true,
                    idx,
                    sib_cnt,
                    sib_bytes,
                ) {
                    return Err(Error::Witness(
                        "a unit claimed public is not a loadable public unit".into(),
                    ));
                }
                class[i] = Class::Public;
                used_pub += 1;
            }
        } else if (seen[s] & SEEN_ASSUMED) != 0 {
            for i in s..e {
                if (seen[i] & SEEN_ASSUMED) == 0 {
                    return Err(Error::Witness("unit is partly assumed".into()));
                }
                class[i] = Class::Assumed;
                used_assumed += 1;
            }
        } else {
            for i in s..e {
                if (seen[i] & SEEN_EST) == 0 {
                    return Err(Error::Witness("missing witness entry".into()));
                }
                let mut pr = Reader {
                    b: witness_raw,
                    pos: est_pos[i] as usize,
                };
                let left = read_raw_neighbor(&mut pr)?;
                let right = read_raw_neighbor(&mut pr)?;
                if !verify_non_membership_raw_cached(
                    root,
                    leaf_count,
                    index.key(i),
                    left,
                    right,
                    &mut neighbor_cache,
                ) {
                    return Err(Error::Witness(
                        "a private declaration's name is in the public environment".into(),
                    ));
                }
                class[i] = Class::Established;
                used_est += 1;
            }
        }
    }

    if used_pub != pub_count
        || used_assumed != assumed_count
        || used_est != est_count
        || !extra_pub.is_empty()
        || !extra_assumed.is_empty()
        || !extra_est.is_empty()
    {
        return Err(Error::Witness("unused witness entries".into()));
    }

    Ok(class)
}

fn check_leaf_rules_indexed(
    request: &GuestRequest,
    ef: &ExportFile<'_>,
    index: &GuestIndex,
    digests: &mut GuestDigests<'_, '_, 'static>,
    class: &[Class],
) -> Result<Option<(usize, Digest32)>, Error> {
    if request
        .axiom_whitelist
        .iter()
        .any(|w| w.name == NEVER_ADMITTED)
    {
        return Err(Error::Policy("sorryAx in the whitelist".into()));
    }
    let never = name_key_of_str(NEVER_ADMITTED);
    for i in 0..index.len() {
        let public = class[i] == Class::Public;
        match index.kinds[i] {
            Kind::Axiom if !public => return Err(Error::Policy("private axiom".into())),
            Kind::Axiom => {
                let d = digests.decl_digest(i)?;
                let ok =
                    index.key(i) != never && request.axiom_whitelist.iter().any(|w| w.digest == d);
                if !ok {
                    return Err(Error::Policy("axiom outside the whitelist".into()));
                }
            }
            Kind::Quot if !public => return Err(Error::Policy("private Quot declaration".into())),
            _ => {}
        }
    }
    for s in KERNEL_NAMES {
        if let Some(i) = index.find_key(&name_key_of_str(s)) {
            if class[i] != Class::Public {
                return Err(Error::Policy(
                    "a kernel-special name is declared privately".into(),
                ));
            }
        }
    }
    let unchecked: Vec<bool> = class.iter().map(|c| !c.is_checked()).collect();
    check_block_staging_ranges(
        ef,
        &index.kinds,
        index.units.iter().map(|&(s, e)| (s as usize, e as usize)),
        &unchecked,
    )?;

    let Some(t) = index.find_key(&name_key_of_str(&request.target)) else {
        return Ok(None);
    };
    if !class[t].is_checked() {
        return Ok(None);
    }
    if index.kinds[t] != Kind::Theorem {
        return Err(Error::Policy("target must be a private theorem".into()));
    }
    Ok(Some((t, digests.statement_digest(t)?)))
}

/// How one declaration of an export is bound. Derived once per unit from the witness, and the
/// only thing the later steps look at.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Class {
    /// Loaded by Merkle proof against the public-environment root, and not checked.
    Public,
    /// In a leaf only. Private, and checked by an earlier leaf: loaded without a proof and not
    /// checked here. The leaf commits its name with the unit digest it computed from what it
    /// loaded, and the aggregator requires an earlier leaf to have established exactly that.
    Assumed,
    /// Private: proved absent from the public tree, and type-checked here.
    Established,
}

impl Class {
    /// Whether the checker runs on the declaration here. The one predicate behind both
    /// decisions of [`check_declarations`]: a theorem becomes an axiom exactly when this is
    /// false, and a declaration is checked exactly when it is true.
    fn is_checked(self) -> bool {
        self == Class::Established
    }
}

/// The witness entries by name key, one map per class. An entry leaves its map when its
/// declaration uses it.
struct Entries<'w> {
    public: DetMap<&'w [u8], &'w MembershipProof>,
    assumed: DetMap<&'w [u8], ()>,
    established: DetMap<&'w [u8], &'w NonMembershipProof>,
}

/// One map of [`Entries`]; a key twice in one list is refused.
fn index<'w, V>(
    entries: impl Iterator<Item = (&'w [u8], V)>,
    list: &str,
) -> Result<DetMap<&'w [u8], V>, Error> {
    let mut map = DetMap::default();
    for (k, v) in entries {
        if map.insert(k, v).is_some() {
            return Err(Error::Witness(format!("duplicate {list} entry")));
        }
    }
    Ok(map)
}

/// Decode a binary export, require the one format the guest accepts, and analyse it.
#[cfg(feature = "host")]
fn load(export_bin: &[u8]) -> Result<(ExportFile<'static>, Analysis), Error> {
    // An unsafe or partial record is refused while decoding, before nanoda would exit on it.
    let (ef, format) = parse_export_binary(export_bin)?;
    if format != LEAN_EXPORT_FORMAT {
        return Err(Error::Policy("unsupported export format".into()));
    }
    let a = Analysis::new(&ef)?;
    Ok((ef, a))
}

/// The class of every declaration. Every declaration needs exactly one witness entry, every
/// entry must be used, and all members of a unit are in one class. A unit's class is the list
/// that holds its first name; a name in no list is taken as established, and the entry it then
/// lacks refuses it.
#[cfg(feature = "host")]
fn classify(
    a: &Analysis,
    root: &Digest32,
    leaf_count: u64,
    mut w: Entries<'_>,
) -> Result<Vec<Class>, Error> {
    let n = leaf_count;
    let mut class = vec![None; a.keys.len()];
    for &(s, e, digest) in &a.units {
        let first = a.keys[s].as_slice();
        let unit = if w.public.contains_key(first) {
            Class::Public
        } else if w.assumed.contains_key(first) {
            Class::Assumed
        } else {
            Class::Established
        };
        for i in s..e {
            let k = a.keys[i].as_slice();
            match unit {
                Class::Public => {
                    let p = w
                        .public
                        .remove(k)
                        .ok_or_else(|| Error::Witness("unit is partly public".into()))?;
                    if !verify_membership(root, n, k, &digest, true, p) {
                        return Err(Error::Witness(
                            "a unit claimed public is not a loadable public unit".into(),
                        ));
                    }
                }
                Class::Assumed => {
                    w.assumed
                        .remove(k)
                        .ok_or_else(|| Error::Witness("unit is partly assumed".into()))?;
                }
                Class::Established => {
                    let p = w
                        .established
                        .remove(k)
                        .ok_or_else(|| Error::Witness("missing witness entry".into()))?;
                    if !verify_non_membership(root, n, k, p) {
                        return Err(Error::Witness(
                            "a private declaration's name is in the public environment".into(),
                        ));
                    }
                }
            }
            class[i] = Some(unit);
        }
    }
    if !w.public.is_empty() || !w.assumed.is_empty() || !w.established.is_empty() {
        return Err(Error::Witness("unused witness entries".into()));
    }
    // Every declaration is in one unit, so none is left without a class; if one were, it is
    // refused, never given a default.
    class
        .into_iter()
        .map(|c| c.ok_or_else(|| Error::Witness("missing witness entry".into())))
        .collect()
}

/// The rules that need no type checking: the axiom, `Quot` and kernel-name policy, and the
/// staging rule for the inductive blocks checked here. Then the target: if this export
/// establishes `request.target`, its index in the export and its statement digest; `None` if
/// the name is absent or not established here.
#[cfg(feature = "host")]
fn check_rules(
    request: &GuestRequest,
    ef: &ExportFile<'_>,
    a: &Analysis,
    class: &[Class],
) -> Result<Option<(usize, Digest32)>, Error> {
    // Axioms and Quot come only from the public environment; public axioms must be whitelisted.
    // An assumed declaration is private: none of the three may be assumed either.
    if request
        .axiom_whitelist
        .iter()
        .any(|w| w.name == NEVER_ADMITTED)
    {
        return Err(Error::Policy("sorryAx in the whitelist".into()));
    }
    let never = name_key_of_str(NEVER_ADMITTED);
    for i in 0..a.keys.len() {
        let public = class[i] == Class::Public;
        match a.kinds[i] {
            Kind::Axiom if !public => return Err(Error::Policy("private axiom".into())),
            Kind::Axiom => {
                let ok = a.keys[i] != never
                    && request
                        .axiom_whitelist
                        .iter()
                        .any(|w| w.digest == a.decl_digests[i]);
                if !ok {
                    return Err(Error::Policy("axiom outside the whitelist".into()));
                }
            }
            Kind::Quot if !public => return Err(Error::Policy("private Quot declaration".into())),
            _ => {}
        }
    }
    // Names the kernel treats specially may only come from the public environment.
    let kernel: DetSet<Vec<u8>> = KERNEL_NAMES.iter().map(|s| name_key_of_str(s)).collect();
    for i in 0..a.keys.len() {
        if kernel.contains(&a.keys[i]) && class[i] != Class::Public {
            return Err(Error::Policy(
                "a kernel-special name is declared privately".into(),
            ));
        }
    }

    // nanoda checks a block's types and constructors with the whole block (constructors and
    // recursors included) in scope, reduces constructor types first, and accepts shapes Lean's
    // kernel refuses (nanoda_lib#100, nanoda_lib#95, nanoda_lib#101). Hold the blocks nanoda
    // checks here to what Lean's kernel requires of a block as written, before nanoda sees them.
    let unchecked: Vec<bool> = class.iter().map(|c| !c.is_checked()).collect();
    check_block_staging(ef, a, &unchecked)?;

    // Target: a theorem established here; its digest is computed before anything changes.
    let Some(t) = a.find_key(&name_key_of_str(&request.target)) else {
        return Ok(None);
    };
    if !class[t].is_checked() {
        return Ok(None);
    }
    if a.kinds[t] != Kind::Theorem {
        return Err(Error::Policy("target must be a private theorem".into()));
    }
    Ok(Some((t, a.statement(&request.target)?.0)))
}

/// Turn `ef`'s declaration `i` into an axiom of its type if it is a theorem.
fn theorem_to_axiom(ef: &mut ExportFile<'static>, i: usize) {
    let (_, d) = ef.declars.get_index_mut(i).unwrap();
    if let Declar::Theorem { info, .. } = d {
        *d = Declar::Axiom { info: *info };
    }
}

/// What to tell the author of a proof that is refused only because of sealing
/// ([`passes_without_sealing`]).
#[cfg(feature = "host")]
pub const UNFOLDING_ADVICE: &str =
    "in a proof made in several parts a private theorem counts as an axiom of its type once it \
     is checked, so a later proof cannot use its proof term, which Lean's kernel, and a proof \
     in one run, would unfold. This proof passes when it may: state the theorem whose proof it \
     unfolds as a definition (`def`) instead, whose value stays visible to the proofs after it";

/// Host side, for a proof the check has refused by a type error: whether the same check
/// accepts it when checked theorems stay theorems. If so, [`UNFOLDING_ADVICE`] says what its
/// author can do. The check runs on a thread of its own with a deep stack; its refusal is a
/// panic of nanoda, printed like any other.
#[cfg(feature = "host")]
pub fn passes_without_sealing(
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &PublicWitness,
) -> bool {
    let (request, export_bin, witness) = (request.clone(), export_bin.to_vec(), witness.clone());
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || check_unsplit(&request, &export_bin, &witness, false, |_| {}).is_ok())
        .expect("a thread for the check")
        .join()
        .unwrap_or(false)
}

/// What an observer is told while a check runs. The guest passes an observer that does
/// nothing, so none of this is in its code; the host's profile run measures between the events
/// (see `check_export_binary_observed`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckEvent {
    /// The export is decoded and analysed.
    Loaded,
    /// The witness and the rules are checked; type checking starts.
    Ready,
    /// The checker is about to run on the declaration at this index of the export. For an
    /// inductive type this is the check of its whole block; the block's other members follow
    /// as declarations of their own.
    Before(usize),
    /// The checker has returned from the declaration at this index.
    After(usize),
}

/// The type checking. First every theorem that is not checked here becomes an axiom of its
/// type: its digest binds its type and not its proof, and nanoda unfolds theorem values, so the
/// prover's proof body must never be used. Then nanoda checks every other declaration in export
/// order (an inductive checks its block), each in the environment of the declarations before
/// it. With `seal`, a checked theorem becomes an axiom too, for the declarations after it.
/// Type errors panic inside nanoda. Returns the declarations checked, in order.
fn check_declarations(
    ef: &mut ExportFile<'static>,
    class: &[Class],
    seal: bool,
    mut observe: impl FnMut(CheckEvent),
) -> Vec<usize> {
    for (i, c) in class.iter().enumerate() {
        if !c.is_checked() {
            theorem_to_axiom(ef, i);
        }
    }
    let mut ws = ef.new_workspace();
    let mut checked = Vec::new();
    for (i, c) in class.iter().enumerate() {
        if c.is_checked() {
            observe(CheckEvent::Before(i));
            ef.check_declar_at(i, &mut ws);
            if seal {
                theorem_to_axiom(ef, i);
            }
            checked.push(i);
            observe(CheckEvent::After(i));
        }
    }
    checked
}

/// The single run in steps ([`check_unsplit`]), telling `observe` where the check stands: once
/// the export is loaded, once type checking starts, and before and after the check of every
/// private declaration, in checked order. For the host's profile of one run (bytes allocated,
/// heap and stack per declaration); the verdict is that of [`check_export_binary`].
#[cfg(feature = "host")]
pub fn check_export_binary_observed(
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &PublicWitness,
    observe: &mut dyn FnMut(CheckEvent),
) -> Result<PublicStatement, Error> {
    check_unsplit(request, export_bin, witness, false, observe)
}

/// [`check_export_binary_observed`] with a checked theorem sealed from then on, as a leaf seals
/// it: the single run that refuses what every leaf refuses, for tests.
#[cfg(feature = "host")]
pub fn check_export_binary_sealed_observed(
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &PublicWitness,
    observe: &mut dyn FnMut(CheckEvent),
) -> Result<PublicStatement, Error> {
    check_unsplit(request, export_bin, witness, true, observe)
}

/// The single run made of the shared steps. The default guest runs [`check_export_binary`]
/// instead, which must do the same thing (`legacy.rs` holds the two to each other and to the
/// check before the steps); this is the host's form of it, for the profile run and for
/// [`passes_without_sealing`]. With `seal`, a checked theorem becomes an axiom of its type for
/// the declarations after it.
#[cfg(feature = "host")]
pub(crate) fn check_unsplit(
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &PublicWitness,
    seal: bool,
    mut observe: impl FnMut(CheckEvent),
) -> Result<PublicStatement, Error> {
    let (mut ef, a) = load(export_bin)?;
    observe(CheckEvent::Loaded);
    let entries = Entries {
        public: index(
            witness.public.iter().map(|(k, p)| (k.as_slice(), p)),
            "public",
        )?,
        // The unsplit check assumes nothing: every private declaration is checked here.
        assumed: DetMap::default(),
        established: index(
            witness.private.iter().map(|(k, p)| (k.as_slice(), p)),
            "private",
        )?,
    };
    let class = classify(&a, &request.public_env_root, witness.leaf_count, entries)?;
    // The target must be a private theorem of this export.
    let statement_digest = match check_rules(request, &ef, &a, &class)? {
        Some((_, digest)) => digest,
        None if a.find_key(&name_key_of_str(&request.target)).is_none() => {
            return Err(Error::Policy("target not found".into()))
        }
        None => return Err(Error::Policy("target must be a private theorem".into())),
    };
    drop(a);
    observe(CheckEvent::Ready);
    check_declarations(&mut ef, &class, seal, observe);

    Ok(PublicStatement {
        format_version: FORMAT_VERSION,
        checker_id: checker_id(),
        lean_export_format: LEAN_EXPORT_FORMAT.to_string(),
        target: request.target.clone(),
        statement_digest,
        public_env_root: request.public_env_root,
        axiom_whitelist_digest: axiom_whitelist_digest(&request.axiom_whitelist),
    })
}

/// Whether a leaf turns a theorem into an axiom of its type as soon as it has checked it, so
/// that the declarations after it in the same leaf see it as the later leaves do. On: for the
/// exports the host writes, whether a private proof is accepted does not depend on where it
/// was cut, and a proof that needs a private theorem's proof unfolded is refused in every cut.
/// Off: inside one leaf a later declaration may unfold the proof of an earlier theorem, and
/// acceptance depends on the cut.
///
/// The single run never seals: the default guest's check ([`check_export_binary`]) lets a
/// later declaration unfold the proof of an earlier private theorem, as Lean's kernel does,
/// and [`check_unsplit`] follows it. So a proof that unfolds such a proof passes the single
/// run and is refused in every cut; [`passes_without_sealing`] tells the difference, and
/// [`UNFOLDING_ADVICE`] says what to do about it.
///
/// What an accepted run shows does not depend on the setting, on where a proof is cut, or on
/// what the prover leaves out of an export: every private declaration it accepted is well
/// typed in Lean's type theory, given the public environment, the admitted axioms and the
/// private declarations before it. Which proofs are accepted can depend on what the prover
/// leaves out: a declaration that is loaded without being checked may name a definition the
/// export does not hold, which the checker then takes for a constant of unknown value, as it
/// takes a sealed theorem. What is derived with such a constant holds for any value of it, so
/// nothing false is accepted, but a check that fails with the value in reach can pass without
/// it.
///
/// The setting is part of the split checker's identity
/// ([`checker_id_split`](crate::checker_id_split)), which is not the single run's
/// ([`checker_id`](crate::checker_id)).
pub const LEAF_SEALS_CHECKED_THEOREMS: bool = true;

/// What a leaf program fixes about its check. The default is the leaf guest's: this build's
/// setting with this build's checker identity, which covers the setting.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeafOptions {
    /// The identity of the checker the leaf program runs, which enters the leaf's context. It
    /// has to name a checker with the setting below, as
    /// [`checker_id_split_with`](crate::checker_id_split_with) does.
    pub checker_id: Digest32,
    /// See [`LEAF_SEALS_CHECKED_THEOREMS`].
    pub seal_checked_theorems: bool,
}

impl Default for LeafOptions {
    fn default() -> Self {
        Self {
            checker_id: crate::checker_id_split(),
            seal_checked_theorems: LEAF_SEALS_CHECKED_THEOREMS,
        }
    }
}

/// What a leaf's check returns: the record to commit, and the two lists the record's digests
/// are over, which the host hands to the aggregator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeafChecked {
    pub record: LeafRecord,
    /// Every declaration the leaf loaded as assumed, in the order of its export.
    pub assumed: Vec<ListEntry>,
    /// Every declaration the leaf type-checked, in the order it checked them.
    pub established: Vec<ListEntry>,
}

/// Leaf guest entry point after `parse_export_binary` has finished and the raw export buffer has
/// already been dropped. Stream-verifies raw `PLW\x03` witness bytes without allocating a
/// [`LeafWitness`], computes canonical digests via [`GuestIndex`] / [`GuestDigests`] without
/// scanning proof terms, drops all witness and digest state before `nanoda_lib` type-checking
/// begins, and returns the [`LeafRecord`] to commit.
pub fn check_parsed_leaf_raw_witness(
    request: &GuestRequest,
    ef: ExportFile<'static>,
    format: &str,
    witness_raw: Vec<u8>,
    salt: &[u8; 32],
) -> Result<LeafRecord, Error> {
    check_parsed_leaf_raw_witness_with(
        &LeafOptions::default(),
        request,
        ef,
        format,
        witness_raw,
        salt,
    )
}

/// [`check_parsed_leaf_raw_witness`] for a leaf program with custom [`LeafOptions`].
pub fn check_parsed_leaf_raw_witness_with(
    options: &LeafOptions,
    request: &GuestRequest,
    mut ef: ExportFile<'static>,
    format: &str,
    witness_raw: Vec<u8>,
    salt: &[u8; 32],
) -> Result<LeafRecord, Error> {
    if format != LEAN_EXPORT_FORMAT {
        return Err(Error::Policy("unsupported export format".into()));
    }
    let mut opt_witness = Some(witness_raw);
    let (class, record) = ef.with_ctx(|ctx| -> Result<(Vec<Class>, LeafRecord), Error> {
        let index = GuestIndex::new(&ef, ctx)?;
        let mut digests = GuestDigests::new(&ef, &index, ctx);
        let raw = opt_witness.take().unwrap();
        let class = verify_raw_leaf_witness(&request.public_env_root, &raw, &index, &mut digests)?;
        drop(raw);

        let target_decl = check_leaf_rules_indexed(request, &ef, &index, &mut digests, &class)?;
        let assumed_len = class.iter().filter(|&&c| c == Class::Assumed).count();
        let established_len = class.iter().filter(|&&c| c.is_checked()).count();
        if established_len == 0 {
            return Err(Error::Policy("the leaf establishes nothing".into()));
        }

        let mut assumed_hasher = ListHasher::new(ListKind::Assumed, assumed_len);
        let mut established_hasher = ListHasher::new(ListKind::Established, established_len);
        let mut est_seen = 0u32;
        let mut target_idx = None;
        for (i, &c) in class.iter().enumerate() {
            match c {
                Class::Public => {}
                Class::Assumed => {
                    let digest = digests.unit_digest(index.unit_of[i] as usize)?;
                    assumed_hasher.entry_parts(index.key(i), &digest);
                }
                Class::Established => {
                    if let Some((t, _)) = target_decl {
                        if i == t {
                            target_idx = Some(est_seen);
                        }
                    }
                    let digest = digests.unit_digest(index.unit_of[i] as usize)?;
                    established_hasher.entry_parts(index.key(i), &digest);
                    est_seen += 1;
                }
            }
        }
        let target = match target_decl {
            None => None,
            Some((_, statement_digest)) => Some(TargetReport {
                index: target_idx
                    .ok_or_else(|| Error::Policy("the target was not checked".into()))?,
                statement_digest,
            }),
        };
        let record = LeafRecord {
            context: split_context(
                &options.checker_id,
                &request.public_env_root,
                &axiom_whitelist_digest(&request.axiom_whitelist),
            ),
            assumed_commitment: assumed_hasher.finish(),
            established_commitment: established_hasher.finish(),
            target,
            salt: *salt,
        };
        Ok((class, record))
    })?;

    check_declarations(&mut ef, &class, options.seal_checked_theorems, |_| {});
    Ok(record)
}

/// Check one leaf: a binary export in which every declaration is public, assumed or
/// established. On success, the record to commit. This is what the leaf guest runs.
///
/// The steps are those of [`check_unsplit`]. A leaf differs in three things. It may
/// assume declarations. The request's target is not required: the leaf reports the target if
/// it establishes it, and reports nothing otherwise. And it returns a [`LeafRecord`] in place
/// of the statement.
pub fn check_leaf(
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &LeafWitness,
    salt: &[u8; 32],
) -> Result<LeafChecked, Error> {
    check_leaf_with(&LeafOptions::default(), request, export_bin, witness, salt)
}

/// [`check_leaf`] for a leaf program with other [`LeafOptions`].
pub fn check_leaf_with(
    options: &LeafOptions,
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &LeafWitness,
    salt: &[u8; 32],
) -> Result<LeafChecked, Error> {
    check_leaf_steps(options, request, export_bin, witness, salt, |_| {})
}

/// [`check_leaf`] on the binary encoding of an NDJSON export.
#[cfg(feature = "host")]
pub fn check_leaf_ndjson(
    request: &GuestRequest,
    export_ndjson: &[u8],
    witness: &LeafWitness,
    salt: &[u8; 32],
) -> Result<LeafChecked, Error> {
    check_leaf(request, &encode_export(export_ndjson)?, witness, salt)
}

/// [`check_leaf`], telling `observe` where the check stands, as
/// [`check_export_binary_observed`] does.
#[cfg(feature = "host")]
pub fn check_leaf_observed(
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &LeafWitness,
    salt: &[u8; 32],
    observe: &mut dyn FnMut(CheckEvent),
) -> Result<LeafChecked, Error> {
    check_leaf_steps(
        &LeafOptions::default(),
        request,
        export_bin,
        witness,
        salt,
        observe,
    )
}

fn classify_indexed(
    index: &GuestIndex,
    digests: &mut GuestDigests<'_, '_, 'static>,
    root: &Digest32,
    leaf_count: u64,
    mut w: Entries<'_>,
) -> Result<Vec<Class>, Error> {
    let n = leaf_count;
    let mut class = vec![Class::Established; index.len()];
    for (u, &(s_u32, e_u32)) in index.units.iter().enumerate() {
        let (s, e) = (s_u32 as usize, e_u32 as usize);
        let first = index.key(s);
        let unit = if w.public.contains_key(first) {
            Class::Public
        } else if w.assumed.contains_key(first) {
            Class::Assumed
        } else {
            Class::Established
        };
        let pub_digest = if unit == Class::Public {
            Some(digests.unit_digest(u)?)
        } else {
            None
        };
        for (i, slot) in (s..e).zip(&mut class[s..e]) {
            let k = index.key(i);
            match unit {
                Class::Public => {
                    let p = w
                        .public
                        .remove(k)
                        .ok_or_else(|| Error::Witness("unit is partly public".into()))?;
                    if !verify_membership(root, n, k, pub_digest.as_ref().unwrap(), true, p) {
                        return Err(Error::Witness(
                            "a unit claimed public is not a loadable public unit".into(),
                        ));
                    }
                }
                Class::Assumed => {
                    w.assumed
                        .remove(k)
                        .ok_or_else(|| Error::Witness("unit is partly assumed".into()))?;
                }
                Class::Established => {
                    let p = w
                        .established
                        .remove(k)
                        .ok_or_else(|| Error::Witness("missing witness entry".into()))?;
                    if !verify_non_membership(root, n, k, p) {
                        return Err(Error::Witness(
                            "a private declaration's name is in the public environment".into(),
                        ));
                    }
                }
            }
            *slot = unit;
        }
    }
    if !w.public.is_empty() || !w.assumed.is_empty() || !w.established.is_empty() {
        return Err(Error::Witness("unused witness entries".into()));
    }
    Ok(class)
}

/// What the first pass over a leaf's export settles: the class of every declaration, the
/// target's index and digest, the assumed list, and the private list.
type LeafClassified = (
    Vec<Class>,
    Option<(usize, Digest32)>,
    Vec<ListEntry>,
    Vec<Option<ListEntry>>,
);

fn check_leaf_steps(
    options: &LeafOptions,
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &LeafWitness,
    salt: &[u8; 32],
    mut observe: impl FnMut(CheckEvent),
) -> Result<LeafChecked, Error> {
    let (mut ef, format) = parse_export_binary(export_bin)?;
    if format != LEAN_EXPORT_FORMAT {
        return Err(Error::Policy("unsupported export format".into()));
    }
    let (class, target, assumed, mut private) =
        ef.with_ctx(|ctx| -> Result<LeafClassified, Error> {
            let g_index = GuestIndex::new(&ef, ctx)?;
            let mut digests = GuestDigests::new(&ef, &g_index, ctx);
            observe(CheckEvent::Loaded);
            let entries = Entries {
                public: index(
                    witness.public.iter().map(|(k, p)| (k.as_slice(), p)),
                    "public",
                )?,
                assumed: index(
                    witness.assumed.iter().map(|k| (k.as_slice(), ())),
                    "assumed",
                )?,
                established: index(
                    witness.established.iter().map(|(k, p)| (k.as_slice(), p)),
                    "established",
                )?,
            };
            let class = classify_indexed(
                &g_index,
                &mut digests,
                &request.public_env_root,
                witness.leaf_count,
                entries,
            )?;
            let target = check_leaf_rules_indexed(request, &ef, &g_index, &mut digests, &class)?;
            if !class.iter().any(|c| c.is_checked()) {
                return Err(Error::Policy("the leaf establishes nothing".into()));
            }

            let mut private: Vec<Option<ListEntry>> = Vec::with_capacity(class.len());
            for (i, c) in class.iter().enumerate() {
                if *c != Class::Public {
                    let digest = digests.unit_digest(g_index.unit_of[i] as usize)?;
                    private.push(Some(ListEntry {
                        digest,
                        key: g_index.key(i).to_vec(),
                    }));
                } else {
                    private.push(None);
                }
            }
            let assumed: Vec<ListEntry> = (0..class.len())
                .filter(|&i| class[i] == Class::Assumed)
                .map(|i| {
                    private[i]
                        .take()
                        .expect("a private declaration, listed once")
                })
                .collect();
            Ok((class, target, assumed, private))
        })?;

    observe(CheckEvent::Ready);
    // Established: the declarations the checker has run on, in the order it ran.
    let checked = check_declarations(&mut ef, &class, options.seal_checked_theorems, observe);
    // The target is reported by its place among them.
    let target = match target {
        None => None,
        Some((t, statement_digest)) => {
            let index = checked.iter().position(|&i| i == t);
            let index = index.and_then(|i| u32::try_from(i).ok());
            Some(TargetReport {
                index: index.ok_or_else(|| Error::Policy("the target was not checked".into()))?,
                statement_digest,
            })
        }
    };
    let established: Vec<ListEntry> = checked
        .into_iter()
        .map(|i| {
            private[i]
                .take()
                .expect("a private declaration, listed once")
        })
        .collect();

    Ok(LeafChecked {
        record: LeafRecord {
            context: split_context(
                &options.checker_id,
                &request.public_env_root,
                &axiom_whitelist_digest(&request.axiom_whitelist),
            ),
            assumed_commitment: list_digest(ListKind::Assumed, &assumed),
            established_commitment: list_digest(ListKind::Established, &established),
            target,
            salt: *salt,
        },
        assumed,
        established,
    })
}

/// Hold a private inductive block to what Lean's kernel requires of the block as written, before
/// nanoda sees it. `public[i]` says that declaration `i` is not type-checked here; a block of
/// such declarations is not held to the rule.
///
/// The rule rests on nothing declared before the block naming its types. In a single run that
/// holds of every declaration before the block: a public one names public declarations only,
/// and a private one was type-checked when the block did not exist. A leaf alone does not have
/// it: a declaration the leaf assumes is not checked here, and its body could name a type of a
/// block this leaf establishes after it. In a leaf the premise comes from the aggregator's walk
/// ([`split`](crate::split)): an assumed declaration was type-checked by an earlier leaf, so
/// every name in it was public or established before this leaf's turn, and a block of this leaf
/// under such a name is refused by the walk's write-once map. The rule is sound for a leaf only
/// together with that map.
pub fn check_block_staging(
    ef: &ExportFile<'_>,
    a: &Analysis,
    public: &[bool],
) -> Result<(), Error> {
    check_block_staging_ranges(
        ef,
        &a.kinds,
        a.units.iter().map(|&(s, e, _)| (s, e)),
        public,
    )
}

fn check_block_staging_ranges<I>(
    ef: &ExportFile<'_>,
    kinds: &[Kind],
    units: I,
    public: &[bool],
) -> Result<(), Error>
where
    I: IntoIterator<Item = (usize, usize)>,
{
    let err = |m: &str| {
        Err(Error::Policy(format!(
            "inductive block not in Lean's staged form: {m}"
        )))
    };
    for (s, e) in units {
        if kinds[s] != Kind::Inductive || public[s] {
            continue;
        }
        let names: Vec<NamePtr> = (s..e)
            .map(|i| *ef.declars.get_index(i).unwrap().0)
            .collect();
        let types: Vec<NamePtr> = (s..e)
            .filter(|&i| kinds[i] == Kind::Inductive)
            .map(|i| names[i - s])
            .collect();
        let ok = ef.with_ctx(|ctx| -> Result<(), &'static str> {
            let params = |i: usize| -> Option<Vec<NamePtr>> {
                let d = ef.declars.get_index(i).unwrap().1;
                ctx.read_levels_slice(d.info().uparams)
                    .iter()
                    .map(|&l| match ctx.read_level(l) {
                        Level::Param(n, _) => Some(n),
                        _ => None,
                    })
                    .collect()
            };
            let block = params(s).ok_or("a universe parameter is not a parameter")?;
            let num_params = match ef.declars.get_index(s).unwrap().1 {
                Declar::Inductive(k) => k.num_params as usize,
                _ => return Err("a block does not begin with an inductive type"),
            };
            for (i, &kind) in (s..e).zip(&kinds[s..e]) {
                let own = params(i).ok_or("a universe parameter is not a parameter")?;
                let same = own == block
                    || (kind == Kind::Recursor
                        && own.len() == block.len() + 1
                        && own[1..] == block[..]);
                if !same {
                    return Err("a member's universe parameters differ from the block's");
                }
            }
            let mentions = |x| {
                let mut stack = vec![x];
                let mut seen = crate::DetSet::default();
                while let Some(x) = stack.pop() {
                    if !seen.insert(x) {
                        continue;
                    }
                    match ctx.read_expr(x) {
                        Expr::Const { name, .. } if names.contains(&name) => return true,
                        Expr::Proj { ty_name, .. } if names.contains(&ty_name) => return true,
                        Expr::App { fun, arg, .. } => stack.extend([fun, arg]),
                        Expr::Pi {
                            binder_type, body, ..
                        }
                        | Expr::Lambda {
                            binder_type, body, ..
                        } => stack.extend([binder_type, body]),
                        Expr::Let {
                            binder_type,
                            val,
                            body,
                            ..
                        } => stack.extend([binder_type, val, body]),
                        Expr::Proj { structure, .. } => stack.push(structure),
                        _ => {}
                    }
                }
                false
            };
            let uniform = |ty| {
                let mut stack = vec![(ty, 0usize)];
                let mut seen = crate::DetSet::default();
                while let Some((x, depth)) = stack.pop() {
                    if !seen.insert((x, depth)) {
                        continue;
                    }
                    match ctx.read_expr(x) {
                        Expr::Const { name, .. } if types.contains(&name) => {
                            if num_params != 0 {
                                return false;
                            }
                        }
                        Expr::App { fun, arg, .. } => {
                            let (f, args) = ctx.unfold_apps(x);
                            let on_block_type = matches!(
                                ctx.read_expr(f),
                                Expr::Const { name, .. } if types.contains(&name)
                            );
                            if on_block_type && args.len() <= num_params {
                                let applied = args.len() == num_params
                                    && depth >= num_params
                                    && args.iter().enumerate().all(|(i, &a)| {
                                        matches!(
                                            ctx.read_expr(a),
                                            Expr::Var { dbj_idx, .. } if dbj_idx as usize == depth - 1 - i
                                        )
                                    });
                                if !applied {
                                    return false;
                                }
                            } else {
                                stack.extend([(fun, depth), (arg, depth)]);
                            }
                        }
                        Expr::Pi {
                            binder_type, body, ..
                        }
                        | Expr::Lambda {
                            binder_type, body, ..
                        } => stack.extend([(binder_type, depth), (body, depth + 1)]),
                        Expr::Let {
                            binder_type,
                            val,
                            body,
                            ..
                        } => stack.extend([
                            (binder_type, depth),
                            (val, depth),
                            (body, depth + 1),
                        ]),
                        Expr::Proj { structure, .. } => stack.push((structure, depth)),
                        _ => {}
                    }
                }
                true
            };
            for (i, &kind) in (s..e).zip(&kinds[s..e]) {
                let d = ef.declars.get_index(i).unwrap().1;
                let shaped = kind != Kind::Recursor;
                match d {
                    Declar::Inductive(k) if k.num_params as usize != num_params => {
                        return Err("the block's types differ in their number of parameters");
                    }
                    Declar::Constructor(k) => {
                        if k.num_params as usize != num_params {
                            return Err(
                                "a constructor's number of parameters differs from its block's",
                            );
                        }
                        let mut t = d.info().ty;
                        for _ in 0..num_params + k.num_fields as usize {
                            match ctx.read_expr(t) {
                                Expr::Pi { body, .. } => t = body,
                                _ => {
                                    return Err(
                                        "a constructor's type is not written out as a telescope",
                                    )
                                }
                            }
                        }
                        let head = ctx.read_expr(ctx.unfold_apps_fun(t));
                        if !matches!(head, Expr::Const { name, .. } if name == k.inductive_name) {
                            return Err("a constructor's type does not end in its inductive type");
                        }
                        if !uniform(d.info().ty) {
                            return Err("a block type is not applied to the block's parameters");
                        }
                    }
                    _ => {}
                }
                let mut stack: Vec<(ExprPtr, bool)> = vec![(d.info().ty, false)];
                let mut seen = crate::DetSet::default();
                while let Some((x, in_block_arg)) = stack.pop() {
                    if !seen.insert((x, in_block_arg)) {
                        continue;
                    }
                    match ctx.read_expr(x) {
                        Expr::Const { name, levels, .. } => {
                            let is_type = types.contains(&name);
                            match kind {
                                Kind::Inductive if names.contains(&name) => {
                                    return Err("a type refers to its own block")
                                }
                                Kind::Constructor if names.contains(&name) && !is_type => {
                                    return Err(
                                        "a constructor refers to a constructor or recursor of its block",
                                    )
                                }
                                Kind::Constructor if is_type => {
                                    if in_block_arg {
                                        return Err(
                                            "a block type occurs inside the arguments of a block type",
                                        );
                                    }
                                    let ls = ctx.read_levels_slice(levels);
                                    let same = ls.len() == block.len()
                                        && ls.iter().zip(block.iter()).all(|(&l, &p)| {
                                            matches!(ctx.read_level(l), Level::Param(n, _) if n == p)
                                        });
                                    if !same {
                                        return Err(
                                            "a block type is used at other levels than the declared parameters",
                                        );
                                    }
                                }
                                _ => {}
                            }
                        }
                        Expr::App { .. } => {
                            let (f, args) = ctx.unfold_apps(x);
                            let f_expr = ctx.read_expr(f);
                            if shaped
                                && matches!(f_expr, Expr::Lambda { .. })
                                && args.iter().any(|&x| mentions(x))
                            {
                                return Err("a beta-redex over the block in a block's types");
                            }
                            let head_is_type =
                                matches!(f_expr, Expr::Const { name, .. } if types.contains(&name));
                            stack.push((f, in_block_arg));
                            for arg in args {
                                stack.push((arg, in_block_arg || head_is_type));
                            }
                        }
                        Expr::Pi {
                            binder_type, body, ..
                        }
                        | Expr::Lambda {
                            binder_type, body, ..
                        } => {
                            stack.push((binder_type, in_block_arg));
                            stack.push((body, in_block_arg));
                        }
                        Expr::Let {
                            binder_type,
                            val,
                            body,
                            ..
                        } => {
                            if shaped && mentions(val) {
                                return Err("a let over the block in a block's types");
                            }
                            stack.push((binder_type, in_block_arg));
                            stack.push((val, in_block_arg));
                            stack.push((body, in_block_arg));
                        }
                        Expr::Proj {
                            ty_name, structure, ..
                        } => {
                            if kind != Kind::Recursor && names.contains(&ty_name) {
                                return Err("a projection out of a block type inside the block");
                            }
                            stack.push((structure, in_block_arg));
                        }
                        _ => {}
                    }
                }
            }
            Ok(())
        });
        if let Err(m) = ok {
            return err(m);
        }
    }
    Ok(())
}
