//! The guest's checking procedure, also run natively by the host as a fast-failing precheck.
//!
//! A unit (one declaration, or a whole inductive block) is trusted without type checking only if
//! every member name verifies against the public root with the unit digest computed here and
//! `axioms_ok`. Everything else is type-checked by nanoda on the calling thread, in export
//! order. Type errors panic inside nanoda; policy and witness errors return `Err`.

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
    canon::{name_key_of_str, parse_export_binary, Analysis, Kind},
    checker_id,
    merkle::{verify_membership, verify_non_membership},
    DetMap, DetSet, Error, GuestRequest, PublicStatement, PublicWitness, FORMAT_VERSION,
    KERNEL_NAMES, LEAN_EXPORT_FORMAT, NEVER_ADMITTED,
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

/// [`check_export_binary`] on the binary encoding of an NDJSON export.
#[cfg(feature = "host")]
pub fn check_export(
    request: &GuestRequest,
    export_ndjson: &[u8],
    witness: &PublicWitness,
) -> Result<PublicStatement, Error> {
    check_export_binary(request, &encode_export(export_ndjson)?, witness)
}

/// Check a binary export against the request and witness; on success, the statement to commit.
/// This is what the guest runs.
pub fn check_export_binary(
    request: &GuestRequest,
    export_bin: &[u8],
    witness: &PublicWitness,
) -> Result<PublicStatement, Error> {
    // An unsafe or partial record is refused while decoding, before nanoda would exit on it.
    let (mut ef, format) = parse_export_binary(export_bin)?;
    if format != LEAN_EXPORT_FORMAT {
        return Err(Error::Policy("unsupported export format".into()));
    }
    let a = Analysis::new(&ef)?;
    let root = &request.public_env_root;
    let n = witness.leaf_count;

    // Every declaration needs exactly one witness entry, and every entry must be used.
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
    let mut public = vec![false; a.keys.len()];
    for &(s, e, digest) in &a.units {
        let claimed_public = pub_proofs.contains_key(a.keys[s].as_slice());
        for i in s..e {
            let k = a.keys[i].as_slice();
            if claimed_public {
                let p = pub_proofs
                    .remove(k)
                    .ok_or_else(|| Error::Witness("unit is partly public".into()))?;
                if !verify_membership(root, n, k, &digest, true, p) {
                    return Err(Error::Witness(
                        "a unit claimed public is not a loadable public unit".into(),
                    ));
                }
                public[i] = true;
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

    // Axioms and Quot come only from the public environment; public axioms must be whitelisted.
    if request
        .axiom_whitelist
        .iter()
        .any(|w| w.name == NEVER_ADMITTED)
    {
        return Err(Error::Policy("sorryAx in the whitelist".into()));
    }
    let never = name_key_of_str(NEVER_ADMITTED);
    for i in 0..a.keys.len() {
        match a.kinds[i] {
            Kind::Axiom if !public[i] => return Err(Error::Policy("private axiom".into())),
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
            Kind::Quot if !public[i] => {
                return Err(Error::Policy("private Quot declaration".into()))
            }
            _ => {}
        }
    }
    // Names the kernel treats specially may only come from the public environment.
    let kernel: DetSet<Vec<u8>> = KERNEL_NAMES.iter().map(|s| name_key_of_str(s)).collect();
    for i in 0..a.keys.len() {
        if kernel.contains(&a.keys[i]) && !public[i] {
            return Err(Error::Policy(
                "a kernel-special name is declared privately".into(),
            ));
        }
    }

    // nanoda checks a block's types and constructors with the whole block (constructors and
    // recursors included) in scope, reduces constructor types first, and accepts shapes Lean's
    // kernel refuses (nanoda_lib#100, nanoda_lib#95, nanoda_lib#101). Hold private blocks to
    // what Lean's kernel requires of a block as written, before nanoda sees them.
    check_block_staging(&ef, &a, &public)?;

    // Target: a private theorem, type-checked; its digest is computed before anything changes.
    let t = a
        .find_key(&name_key_of_str(&request.target))
        .ok_or_else(|| Error::Policy("target not found".into()))?;
    if a.kinds[t] != Kind::Theorem || public[t] {
        return Err(Error::Policy("target must be a private theorem".into()));
    }
    let (statement_digest, _) = a.statement(&request.target)?;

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
    drop(a);

    // Type-check every private declaration in export order (an inductive checks its block).
    for (i, &is_pub) in public.iter().enumerate() {
        if !is_pub {
            let (_, d) = ef.declars.get_index(i).unwrap();
            ef.check_declar(d);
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
        verifier_challenge: request.verifier_challenge,
    })
}

/// Hold a private inductive block to what Lean's kernel requires of the block as written, before
/// nanoda sees it:
///
/// - Staging. A type of the block does not refer to the block. A constructor's type refers to
///   the block's types only, each at exactly the block's universe parameters.
/// - A constructor's type is written out: a telescope of its parameters and fields that ends in
///   its own inductive type. Lean's kernel reads this telescope without reducing; nanoda
///   reduces first, so a definition or a `let` in head position could stand for the binders or
///   for the result.
/// - Every occurrence of a block type in a constructor's type is applied to the block's
///   parameters, the constructor's leading binders, wherever it stands: in a field at any
///   depth, in the arguments of another type or of a definition. Nothing declared before the
///   block can name its types, so reduction builds no new occurrence, and one that is already
///   applied to the parameters stays so when it is substituted into a container type. nanoda
///   therefore meets no block type with a parameter that mentions the block, the shape
///   nanoda_lib#101 needs.
/// - No block type inside the arguments of a block type, and no `let` value or β-redex argument
///   in the block's types that mentions the block. Lean's kernel accepts some blocks of each kind.
///
/// An inductive type's own type need not be written out. Lean's kernel reads it up to
/// reduction as nanoda does, and accepts `inductive Foo : Arrow` for a definition `Arrow`.
///
/// Names are compared as parser pointers, which is sound because the parser refuses duplicate
/// names and declarations.
pub fn check_block_staging(
    ef: &ExportFile<'_>,
    a: &Analysis,
    public: &[bool],
) -> Result<(), Error> {
    let err = |m: &str| {
        Err(Error::Policy(format!(
            "inductive block not in Lean's staged form: {m}"
        )))
    };
    for &(s, e, _) in &a.units {
        if a.kinds[s] != Kind::Inductive || public[s] {
            continue;
        }
        let names: Vec<NamePtr> = (s..e)
            .map(|i| *ef.declars.get_index(i).unwrap().0)
            .collect();
        let types: Vec<NamePtr> = (s..e)
            .filter(|&i| a.kinds[i] == Kind::Inductive)
            .map(|i| names[i - s])
            .collect();
        let ok = ef.with_ctx(|ctx| -> Result<(), &'static str> {
            let params = |i: usize| -> Option<Vec<NamePtr>> {
                let d = ef.declars.get_index(i).unwrap().1;
                ctx.read_levels(d.info().uparams)
                    .iter()
                    .map(|&l| match ctx.read_level(l) {
                        Level::Param(n, _) => Some(n),
                        _ => None,
                    })
                    .collect()
            };
            let block = params(s).ok_or("a universe parameter is not a parameter")?;
            // One parameter count for the whole block, as in Lean's declaration of it.
            let num_params = match ef.declars.get_index(s).unwrap().1 {
                Declar::Inductive(k) => k.num_params as usize,
                _ => return Err("a block does not begin with an inductive type"),
            };
            for (i, &kind) in (s..e).zip(&a.kinds[s..e]) {
                let own = params(i).ok_or("a universe parameter is not a parameter")?;
                // A recursor may add one leading universe for its motive.
                let same = own == block
                    || (kind == Kind::Recursor && own.len() == block.len() + 1 && own[1..] == block[..]);
                if !same {
                    return Err("a member's universe parameters differ from the block's");
                }
            }
            // Whether an expression mentions a name of the block (only asked of let values and
            // β-redex arguments, which are rare).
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
                        Expr::Pi { binder_type, body, .. } | Expr::Lambda { binder_type, body, .. } => {
                            stack.extend([binder_type, body])
                        }
                        Expr::Let { binder_type, val, body, .. } => stack.extend([binder_type, val, body]),
                        Expr::Proj { structure, .. } => stack.push(structure),
                        _ => {}
                    }
                }
                false
            };
            // Lean's `check_uniform_ind_occs`: whether every occurrence of a block type in a
            // constructor's type is applied to the block's parameters. Under `depth` binders
            // these are the bound variables `depth - 1` down to `depth - num_params`, the
            // constructor's leading binders. An occurrence with more arguments has its indices
            // after the parameters; the application of the parameters and each index are
            // visited as its subterms. The universe levels of an occurrence are checked below.
            let uniform = |ty| {
                let mut stack = vec![(ty, 0usize)];
                let mut seen = crate::DetSet::default();
                while let Some((x, depth)) = stack.pop() {
                    if !seen.insert((x, depth)) {
                        continue;
                    }
                    match ctx.read_expr(x) {
                        // A block type with no argument at all.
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
                        Expr::Pi { binder_type, body, .. } | Expr::Lambda { binder_type, body, .. } => {
                            stack.extend([(binder_type, depth), (body, depth + 1)])
                        }
                        Expr::Let { binder_type, val, body, .. } => {
                            stack.extend([(binder_type, depth), (val, depth), (body, depth + 1)])
                        }
                        Expr::Proj { structure, .. } => stack.push((structure, depth)),
                        _ => {}
                    }
                }
                true
            };
            for (i, &kind) in (s..e).zip(&a.kinds[s..e]) {
                let d = ef.declars.get_index(i).unwrap().1;
                let shaped = kind != Kind::Recursor;
                match d {
                    Declar::Inductive(k) if k.num_params as usize != num_params => {
                        return Err("the block's types differ in their number of parameters");
                    }
                    Declar::Constructor(k) => {
                        if k.num_params as usize != num_params {
                            return Err("a constructor's number of parameters differs from its block's");
                        }
                        // nanoda reduces a constructor's type before it checks it, and the rules
                        // here read the type as written: a type that only reduces to a telescope
                        // would hide its fields from them. So the telescope must be written out,
                        // as Lean's kernel (which does not reduce here) requires anyway. The
                        // counts are the record's own, and a wrong count fails here: too few
                        // binders leave a binder where the result should be, too many run out of
                        // binders.
                        let mut t = d.info().ty;
                        for _ in 0..num_params + k.num_fields as usize {
                            match ctx.read_expr(t) {
                                Expr::Pi { body, .. } => t = body,
                                _ => return Err("a constructor's type is not written out as a telescope"),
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
                                Kind::Inductive if names.contains(&name) => return Err("a type refers to its own block"),
                                Kind::Constructor if names.contains(&name) && !is_type => {
                                    return Err("a constructor refers to a constructor or recursor of its block")
                                }
                                Kind::Constructor if is_type => {
                                    if in_block_arg {
                                        return Err("a block type occurs inside the arguments of a block type");
                                    }
                                    let ls = ctx.read_levels(levels);
                                    let same = ls.len() == block.len()
                                        && ls.iter().zip(block.iter()).all(|(&l, &p)| {
                                            matches!(ctx.read_level(l), Level::Param(n, _) if n == p)
                                        });
                                    if !same {
                                        return Err("a block type is used at other levels than the declared parameters");
                                    }
                                }
                                _ => {}
                            }
                        }
                        Expr::App { .. } => {
                            let (f, args) = ctx.unfold_apps(x);
                            let f_expr = ctx.read_expr(f);
                            if shaped && matches!(f_expr, Expr::Lambda { .. }) && args.iter().any(|&x| mentions(x)) {
                                return Err("a beta-redex over the block in a block's types");
                            }
                            let head_is_type = matches!(f_expr, Expr::Const { name, .. } if types.contains(&name));
                            stack.push((f, in_block_arg));
                            for arg in args {
                                stack.push((arg, in_block_arg || head_is_type));
                            }
                        }
                        Expr::Pi { binder_type, body, .. } | Expr::Lambda { binder_type, body, .. } => {
                            stack.push((binder_type, in_block_arg));
                            stack.push((body, in_block_arg));
                        }
                        Expr::Let { binder_type, val, body, .. } => {
                            if shaped && mentions(val) {
                                return Err("a let over the block in a block's types");
                            }
                            stack.push((binder_type, in_block_arg));
                            stack.push((val, in_block_arg));
                            stack.push((body, in_block_arg));
                        }
                        Expr::Proj { ty_name, structure, .. } => {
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
