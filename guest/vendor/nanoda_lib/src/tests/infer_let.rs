//! The typing of `let`, as Lean's `infer_let` does it: the body is typed under a let-local whose
//! type is the declared type, and the `let` survives in the inferred type only when the body's
//! type mentions the variable. The fixture `test_resources/InferLet` holds one declaration per
//! shape (see its README).
use crate::env::Declar;
use crate::expr::Expr;
use crate::tc::{InferFlag, TypeChecker};
use crate::util::{Config, ExportFile, ExprPtr};
use std::error::Error;
use std::path::PathBuf;

fn fixture() -> Result<ExportFile<'static>, Box<dyn Error>> {
    let config = Config {
        export_file_path: Some(PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/test_resources/InferLet/export"))),
        use_stdin: false,
        permitted_axioms: Some(Vec::new()),
        unpermitted_axiom_hard_error: true,
        nat_extension: true,
        string_extension: true,
        pp_declars: None,
        pp_options: crate::pretty_printer::PpOptions::default(),
        unknown_pp_declar_hard_error: true,
        pp_output_path: None,
        pp_to_stdout: false,
        num_threads: 1,
        print_success_message: false,
        print_axioms: false,
        unsafe_permit_all_axioms: false,
        stack_size_bytes: crate::util::default_stack_size_bytes(),
    };
    Ok(config.to_export_file()?.0)
}

/// The names of the fixture's declarations, in export order.
fn names(ef: &ExportFile) -> Vec<String> {
    ef.with_ctx(|ctx| ef.declars.keys().map(|n| format!("{:?}", ctx.debug_print(*n))).collect())
}

/// What the inferred type of the value of `name` is once its leading `Pi` binders are stripped:
/// `let`, `const`, `var`, `app` (of a variable or constant), or `beta-redex` (a lambda applied).
fn inferred_head(ef: &ExportFile, name: &str, flag: InferFlag) -> String {
    let i = names(ef).iter().position(|n| n == name).unwrap_or_else(|| panic!("{name} not in fixture"));
    let d = &ef.declars[i];
    let val = match d {
        Declar::Definition { val, .. } | Declar::Theorem { val, .. } => *val,
        _ => panic!("{name} has no value"),
    };
    ef.with_tc_and_declar(*d.info(), |tc| {
        let ty = tc.infer(val, flag);
        head_after_binders(tc, ty)
    })
}

fn head_after_binders<'t>(tc: &mut TypeChecker<'_, 't, '_>, ty: ExprPtr<'t>) -> String {
    let mut e = ty;
    loop {
        match tc.ctx.read_expr(e) {
            Expr::Pi { body, .. } => e = body,
            Expr::Let { .. } => return "let".into(),
            Expr::Const { .. } => return "const".into(),
            Expr::Var { .. } => return "var".into(),
            Expr::App { .. } => {
                let (f, _) = tc.ctx.unfold_apps(e);
                return match tc.ctx.read_expr(f) {
                    Expr::Lambda { .. } => "beta-redex".into(),
                    Expr::Var { .. } | Expr::Const { .. } => "app".into(),
                    other => format!("app of {other:?}"),
                };
            }
            other => return format!("{other:?}"),
        }
    }
}

#[test]
fn every_declaration_of_the_fixture_checks() -> Result<(), Box<dyn Error>> {
    let ef = fixture()?;
    let names = names(&ef);
    // the declarations whose check reduces a let-local to its value (`whnf_core`'s zeta arm):
    // `Nat.succ y` under `let T := Nat`, and `x + 4` under `let x := 3`
    for n in ["Priv.letTypeWhnf", "Priv.natLetWhnf", "Priv.letOfLet", "Priv.letUnused"] {
        assert!(names.iter().any(|m| m == n), "{n} not in fixture");
    }
    for (_, d) in ef.declars.iter() {
        ef.check_declar(d);
    }
    Ok(())
}

#[test]
fn dead_lets_are_dropped_and_dependent_lets_are_kept() -> Result<(), Box<dyn Error>> {
    let ef = fixture()?;
    for flag in [InferFlag::Check, InferFlag::InferOnly] {
        // the body's type does not mention the variable: no `let` in the inferred type
        assert_eq!(inferred_head(&ef, "Priv.deadLet", flag), "const");
        assert_eq!(inferred_head(&ef, "Priv.nested", flag), "const");
        assert_eq!(inferred_head(&ef, "Priv.projRedex", flag), "const");
        assert_eq!(inferred_head(&ef, "Priv.projLet", flag), "const");
        assert_eq!(inferred_head(&ef, "Priv.natLetWhnf", flag), "const");
        assert_eq!(inferred_head(&ef, "Priv.letOfLet", flag), "const");
        assert_eq!(inferred_head(&ef, "Priv.letUnused", flag), "const");
        // `Same.rec` with a variable motive: the type `M b h` mentions `h`, the `let` stays
        assert_eq!(inferred_head(&ef, "Priv.keptLet", flag), "let");
        assert_eq!(inferred_head(&ef, "Priv.nestedKept", flag), "let");
        // the body's type `(y : T) → Nat` mentions the let-local `T`
        assert_eq!(inferred_head(&ef, "Priv.letTypeWhnf", flag), "let");
        // a lambda motive with a closed body: `cheap_beta_reduce` removes the dependency on
        // `h`, so the `let` goes; the same reduction in `infer_lambda`
        assert_eq!(inferred_head(&ef, "Priv.letBetaDead", flag), "var");
        assert_eq!(inferred_head(&ef, "Priv.lamBeta", flag), "var");
        // a lambda motive whose body keeps a bound variable is beyond `cheap_beta_reduce`, in
        // Lean too: the `let` is kept and the redex stays in the lambda's type
        assert_eq!(inferred_head(&ef, "Priv.letBetaKept", flag), "let");
        assert_eq!(inferred_head(&ef, "Priv.lamBetaKept", flag), "beta-redex");
    }
    Ok(())
}

#[test]
fn let_local_identity_includes_its_value() -> Result<(), Box<dyn Error>> {
    let ef = fixture()?;
    ef.with_ctx(|ctx| {
        let x = ctx.str1("x");
        let prop = ctx.mk_sort(ctx.zero());
        let one = ctx.succ(ctx.zero());
        let type0 = ctx.mk_sort(one);
        // the same level is reused by consecutive binders: two let-locals at level 0 with
        // different values must be different nodes, or every ExprPtr-keyed cache would alias them
        let l1 = ctx.mk_dbj_let_level(x, prop, type0);
        let open_abstr = ctx.abstr_levels(l1, 0);
        assert!(matches!(ctx.read_expr(open_abstr), Expr::Var { dbj_idx: 0 }));
        assert_eq!(ctx.inst(open_abstr, &[l1]), l1);
        ctx.replace_dbj_level(l1);
        let l2 = ctx.mk_dbj_let_level(x, prop, prop);
        ctx.replace_dbj_level(l2);
        let l3 = ctx.mk_dbj_let_level(x, prop, type0);
        ctx.replace_dbj_level(l3);
        assert_ne!(l1, l2);
        assert!(!ctx.alpha_eq(l1, l2));
        assert_eq!(l1, l3);
        assert_eq!(ctx.dbj_level_counter, 0);
        // a let-local below `start_pos` is left alone by abstraction
        let l4 = ctx.mk_dbj_let_level(x, prop, prop);
        assert_eq!(ctx.abstr_levels(l4, 1), l4);
        ctx.replace_dbj_level(l4);
    });
    Ok(())
}

#[test]
fn cheap_beta_reduce_matches_lean() -> Result<(), Box<dyn Error>> {
    let ef = fixture()?;
    ef.with_ctx(|ctx| {
        use crate::expr::BinderStyle::Default;
        let x = ctx.str1("x");
        let prop = ctx.mk_sort(ctx.zero());
        let one = ctx.succ(ctx.zero());
        let two = ctx.succ(one);
        let (a, b, c) = (ctx.mk_sort(one), ctx.mk_sort(two), prop);
        let (v0, v1) = (ctx.mk_var(0), ctx.mk_var(1));
        // not an application, or an application whose head is not a lambda: unchanged
        assert_eq!(ctx.cheap_beta_reduce(a), a);
        let ab = ctx.mk_app(a, b);
        assert_eq!(ctx.cheap_beta_reduce(ab), ab);
        // the body is closed: `(fun x => c) a` is `c`
        let k = ctx.mk_lambda(x, Default, a, c);
        let e = ctx.mk_app(k, a);
        assert_eq!(ctx.cheap_beta_reduce(e), c);
        // the body is one of the bound variables: `(fun x y => y) a b c` is `b c`
        let inner = ctx.mk_lambda(x, Default, a, v0);
        let g = ctx.mk_lambda(x, Default, a, inner);
        let e = ctx.mk_app(g, a);
        let e = ctx.mk_app(e, b);
        let e = ctx.mk_app(e, c);
        assert_eq!(ctx.cheap_beta_reduce(e), ctx.mk_app(b, c));
        // `(fun x y => y) a`: the remaining body `fun y => y` is closed, so it is the result
        let e = ctx.mk_app(g, a);
        assert_eq!(ctx.cheap_beta_reduce(e), inner);
        // the body keeps a loose variable and is not itself a variable: unchanged
        let body = ctx.mk_app(v1, v0);
        let inner = ctx.mk_lambda(x, Default, a, body);
        let h = ctx.mk_lambda(x, Default, a, inner);
        let e = ctx.mk_app(h, a);
        assert_eq!(ctx.cheap_beta_reduce(e), e);
    });
    Ok(())
}
