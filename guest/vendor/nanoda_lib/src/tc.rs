use crate::env::ReducibilityHint;
use crate::env::{ConstructorData, Declar, DeclarInfo, Env, EnvLimit, InductiveData, RecRule};
use crate::expr::{AppArgs, BinderStyle, Expr, InlineLevels};
use crate::util::{
    nat_div, nat_gcd, nat_land, nat_lor, nat_mod, nat_shl, nat_shr, nat_sub, nat_xor,
    pack_expr_pair, reset_scratch_vec, CheckerWorkspace, ExportFile, ExprPtr, LevelPtr, LevelsPtr,
    NamePtr, SortedPair, TcCache, TcCtx,
};
use num_traits::pow::Pow;
use std::error::Error;

use DeltaResult::*;
use Expr::*;
use InferFlag::*;

/// Communicates the result of lazy delta reduction during definitional equality
/// checking; if we can no longer unfold any definitions, and we weren't already
/// able to show that the expressions were equal using a cheap method, then we return
/// `Exhausted(x, y)`, and continue with more expensive checks. If we were able to cheaply
/// determine that two expressions are or are not equal, we return `FoundEqResult`
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DeltaResult<'a> {
    FoundEqResult(bool),
    Exhausted(ExprPtr<'a>, ExprPtr<'a>),
}

/// An enum for type safety and convenience; used during nat literal reduction, and also for testing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum NatBinOp {
    Add,
    Sub,
    Mul,
    Pow,
    Mod,
    Div,
    Beq,
    Ble,
    Gcd,
    LAnd,
    LOr,
    XOr,
    Shl,
    Shr,
}

/// A flag that accompanies calls to type inference; if the flag is `Check`,
/// we perform additional definitional equality checks (for example, the type of an
/// argument to a lambda is the same type as the binder in the lambda). These checks
/// are costly however, and in some cases we're using inference during reduction of
/// expressions we know to be well-typed, so we can pass the flag `InferOnly` to omit
/// these checks when they are not needed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum InferFlag {
    InferOnly,
    Check,
}

/// Reusable trampoline stack and state-frame pools for `TypeChecker`, held in `CheckerWorkspace`.
pub(crate) struct TcPool<'t> {
    eval_stack: Vec<TcFrame<'t>>,
    free_app: Vec<Box<InferAppState<'t>>>,
    free_lam: Vec<Box<InferLambdaState<'t>>>,
    free_pi: Vec<Box<InferPiState<'t>>>,
    free_binder: Vec<Box<DefEqBinderState<'t>>>,
    free_lazy_delta: Vec<Box<LazyDeltaState<'t>>>,
    free_defeq_body: Vec<Box<DefEqBodyState<'t>>>,
}

impl<'t> TcPool<'t> {
    pub(crate) fn new() -> Self {
        Self {
            eval_stack: Vec::new(),
            free_app: Vec::new(),
            free_lam: Vec::new(),
            free_pi: Vec::new(),
            free_binder: Vec::new(),
            free_lazy_delta: Vec::new(),
            free_defeq_body: Vec::new(),
        }
    }

    pub(crate) fn reset(&mut self) {
        reset_scratch_vec(&mut self.eval_stack);
        // Keep a small hot pool of state boxes across declarations, dropping any deep burst.
        self.free_app.truncate(16);
        self.free_lam.truncate(16);
        self.free_pi.truncate(16);
        self.free_binder.truncate(16);
        self.free_lazy_delta.truncate(16);
        self.free_defeq_body.truncate(16);
    }
}

pub struct TypeChecker<'x, 't, 'p> {
    pub(crate) ctx: &'x mut TcCtx<'t, 'p>,
    pub(crate) env: &'x Env<'x, 't>,
    pub(crate) tc_cache: TcCache<'t>,
    pub(crate) declar_info: Option<DeclarInfo<'t>>,
    eval_stack: Vec<TcFrame<'t>>,
    free_app: Vec<Box<InferAppState<'t>>>,
    free_lam: Vec<Box<InferLambdaState<'t>>>,
    free_pi: Vec<Box<InferPiState<'t>>>,
    free_binder: Vec<Box<DefEqBinderState<'t>>>,
    free_lazy_delta: Vec<Box<LazyDeltaState<'t>>>,
    free_defeq_body: Vec<Box<DefEqBodyState<'t>>>,
}

enum TcRet<'t> {
    Expr(ExprPtr<'t>),
    OptExpr(Option<ExprPtr<'t>>),
    Level(LevelPtr<'t>),
    Bool(bool),
    Delta(DeltaResult<'t>),
}

struct WhnfRecState<'t> {
    orig_e: ExprPtr<'t>,
    const_name: NamePtr<'t>,
    const_levels: LevelsPtr<'t>,
    cheap_proj: bool,
    major: ExprPtr<'t>,
    phase: WhnfRecPhase<'t>,
}

enum WhnfRecPhase<'t> {
    KInferMajorTy,
    KInferNewCtor { major_ty: ExprPtr<'t>, new_ctor_app: ExprPtr<'t> },
    KDefEq { new_ctor_app: ExprPtr<'t> },
    WhnfMajor,
    StrLitWhnf,
    EtaInferType { ind_name: NamePtr<'t> },
    EtaMayBeProp { e_type: ExprPtr<'t> },
}

struct InferAppState<'t> {
    fun: ExprPtr<'t>,
    args: AppArgs<'t>,
    ctx: AppArgs<'t>,
    flag: InferFlag,
    phase: InferAppPhase<'t>,
}

enum InferAppPhase<'t> {
    InferFun,
    InferArg { arg: ExprPtr<'t>, binder_type: ExprPtr<'t>, next_body: ExprPtr<'t> },
    AssertDefEq { arg: ExprPtr<'t>, next_body: ExprPtr<'t>, saved_eager: bool },
    EnsurePi,
}

struct InferLambdaState<'t> {
    cursor: ExprPtr<'t>,
    locals: AppArgs<'t>,
    start_pos: u16,
    flag: InferFlag,
    pending_binder: Option<(NamePtr<'t>, BinderStyle, ExprPtr<'t>)>,
}

struct InferPiState<'t> {
    cursor: ExprPtr<'t>,
    universes: InlineLevels<'t>,
    locals: AppArgs<'t>,
    c0: u16,
    flag: InferFlag,
    pending_binder: Option<(NamePtr<'t>, BinderStyle, ExprPtr<'t>)>,
}

struct InferProjState<'t> {
    ty_name: NamePtr<'t>,
    idx: usize,
    structure: ExprPtr<'t>,
    structure_ty: ExprPtr<'t>,
    structure_ty_may_be_prop: bool,
    inductive_name: NamePtr<'t>,
    num_params: usize,
    struct_ty_args: AppArgs<'t>,
    ctor_ty: ExprPtr<'t>,
    cursor_idx: usize,
    phase: InferProjPhase<'t>,
}

enum InferProjPhase<'t> {
    AfterStructTy,
    AfterStructMayBeProp,
    ParamWhnf,
    FieldWhnf,
    FieldPropCheck { body: ExprPtr<'t> },
    TargetWhnf,
    TargetPropCheck { binder_type: ExprPtr<'t> },
}

struct DefEqBinderState<'t> {
    x: ExprPtr<'t>,
    y: ExprPtr<'t>,
    locals: AppArgs<'t>,
    pending_local: Option<(NamePtr<'t>, BinderStyle, ExprPtr<'t>)>,
}

struct LazyDeltaState<'t> {
    x: ExprPtr<'t>,
    y: ExprPtr<'t>,
    phase: LazyDeltaPhase<'t>,
}

enum LazyDeltaPhase<'t> {
    TryNatX,
    TryNatY,
    UnfoldProjY,
    UnfoldProjX,
    DeltaXOnly,
    DeltaYOnly,
    CongrArgs {
        l_levels: LevelsPtr<'t>,
        r_levels: LevelsPtr<'t>,
        l_args: AppArgs<'t>,
        r_args: AppArgs<'t>,
    },
    DeltaBothWaitX,
    DeltaBothWaitY,
}

struct DefEqBodyState<'t> {
    x_n: ExprPtr<'t>,
    y_n: ExprPtr<'t>,
    phase: DefEqBodyPhase<'t>,
}

enum DefEqBodyPhase<'t> {
    ProofIrrelInferX,
    ProofIrrelSortX { l_type: ExprPtr<'t> },
    ProofIrrelInferY { l_type: ExprPtr<'t> },
    LazyDelta,
    AfterLocalEq,
    ProjCheapWhnfL { ty_name: NamePtr<'t>, idx: usize, sl: ExprPtr<'t>, sr: ExprPtr<'t> },
    ProjCheapWhnfR { ty_name: NamePtr<'t>, idx: usize, sl: ExprPtr<'t>, sr: ExprPtr<'t>, sl_n: ExprPtr<'t> },
    ProjLazyDelta { ty_name: NamePtr<'t>, idx: usize },
    ProjCoreLhs { ty_name: NamePtr<'t>, idx: usize, sx: ExprPtr<'t>, sy: ExprPtr<'t> },
    ProjCoreRhs { sx: ExprPtr<'t>, sy: ExprPtr<'t>, opt_xi: Option<ExprPtr<'t>> },
    AfterProjEq,
    FullWhnfX { xn0: ExprPtr<'t>, yn0: ExprPtr<'t> },
    FullWhnfY { xn0: ExprPtr<'t>, yn0: ExprPtr<'t> },
    AppArgs {
        f1: ExprPtr<'t>,
        f2: ExprPtr<'t>,
        args1: AppArgs<'t>,
        args2: AppArgs<'t>,
        idx: usize,
    },
    AppFun,
    Eta1InferYTy,
    Eta1DefEq,
    Eta2InferXTy,
    Eta2DefEq,
    EtaStruct1InferX {
        ind_name: NamePtr<'t>,
        num_params: usize,
        args: AppArgs<'t>,
    },
    EtaStruct1InferY {
        ind_name: NamePtr<'t>,
        num_params: usize,
        args: AppArgs<'t>,
        x_type: ExprPtr<'t>,
    },
    EtaStruct1Fields {
        lhs: ExprPtr<'t>,
        ind_name: NamePtr<'t>,
        num_params: usize,
        args: AppArgs<'t>,
        idx: usize,
    },
    EtaStruct2InferX {
        ind_name: NamePtr<'t>,
        num_params: usize,
        args: AppArgs<'t>,
    },
    EtaStruct2InferY {
        ind_name: NamePtr<'t>,
        num_params: usize,
        args: AppArgs<'t>,
        x_type: ExprPtr<'t>,
    },
    EtaStruct2Fields {
        lhs: ExprPtr<'t>,
        ind_name: NamePtr<'t>,
        num_params: usize,
        args: AppArgs<'t>,
        idx: usize,
    },
    StrLit1Whnf,
    StrLit1DefEq,
    StrLit2Whnf,
    StrLit2DefEq,
    UnitInferXTy,
    UnitInferYTy { x_ty: ExprPtr<'t> },
}

enum TcFrame<'t> {
    // Calls (processed when `ret.is_none()`)
    CallInfer(ExprPtr<'t>, InferFlag),
    CallWhnf(ExprPtr<'t>),
    CallWhnfNoUnfold { e: ExprPtr<'t>, cheap_proj: bool },
    CallTryReduceNat(ExprPtr<'t>),
    CallReduceProjCore { ty_name: NamePtr<'t>, idx: usize, structure: ExprPtr<'t> },
    CallInferThenWhnf(ExprPtr<'t>, InferFlag),
    CallInferSortOf(ExprPtr<'t>, InferFlag, &'static str),
    CallDefEq(ExprPtr<'t>, ExprPtr<'t>),
    CallDefEqBinder(ExprPtr<'t>, ExprPtr<'t>),
    CallLazyDeltaStep(ExprPtr<'t>, ExprPtr<'t>),

    // Continuations (processed when `ret.is_some()`)
    ContWhnfAfterInfer,
    ContEnsureSort(&'static str),
    ContBoolToDelta,

    ContWhnfAfterNoUnfold { orig: ExprPtr<'t> },
    ContWhnfAfterNat { orig: ExprPtr<'t>, whnfd: ExprPtr<'t> },

    ContNatSuccAfterWhnf,
    ContNatBinAfterLhs { y: ExprPtr<'t>, op: NatBinOp },
    ContNatBinAfterRhs { x_whnf: ExprPtr<'t>, op: NatBinOp },
    ContReduceProjCoreAfterStr { ty_name: NamePtr<'t>, idx: usize },

    ContWhnfNoUnfoldTrail(AppArgs<'t>),
    ContWhnfProjAfterStruct {
        orig_e: ExprPtr<'t>,
        e_fun: ExprPtr<'t>,
        ty_name: NamePtr<'t>,
        idx: usize,
        cheap_proj: bool,
    },
    ContWhnfProjAfterCore {
        orig_e: ExprPtr<'t>,
        e_fun: ExprPtr<'t>,
        cheap_proj: bool,
    },
    ContWhnfQuotAfterWhnf {
        orig_e: ExprPtr<'t>,
        rest_idx: usize,
        cheap_proj: bool,
    },
    ContWhnfRec(WhnfRecState<'t>),

    ContInferCache { e: ExprPtr<'t>, flag: InferFlag },
    ContInferApp(Box<InferAppState<'t>>),
    ContInferLambda(Box<InferLambdaState<'t>>),
    ContInferLambdaFinish(Box<InferLambdaState<'t>>),
    ContInferPi(Box<InferPiState<'t>>),
    ContInferPiFinish(Box<InferPiState<'t>>),
    ContInferLetAfterSort {
        binder_name: NamePtr<'t>,
        binder_type: ExprPtr<'t>,
        val: ExprPtr<'t>,
        body: ExprPtr<'t>,
        flag: InferFlag,
    },
    ContInferLetAfterVal {
        binder_name: NamePtr<'t>,
        binder_type: ExprPtr<'t>,
        val: ExprPtr<'t>,
        body: ExprPtr<'t>,
        flag: InferFlag,
    },
    ContInferLetAfterEq {
        binder_name: NamePtr<'t>,
        binder_type: ExprPtr<'t>,
        val: ExprPtr<'t>,
        body: ExprPtr<'t>,
        flag: InferFlag,
    },
    /// The body's type has been inferred under the let-local `local`; close the binder.
    ContInferLetFinish {
        local: ExprPtr<'t>,
        start_pos: u16,
    },
    ContInferProj(Box<InferProjState<'t>>),

    ContDefEqBinder(Box<DefEqBinderState<'t>>),
    ContDefEqBinderCleanup { num_locals: u16 },
    ContLazyDelta(Box<LazyDeltaState<'t>>),

    ContDefEqCheapWhnfX {
        orig_x: ExprPtr<'t>,
        orig_y: ExprPtr<'t>,
        eager: bool,
    },
    ContDefEqCheapWhnfY {
        orig_x: ExprPtr<'t>,
        orig_y: ExprPtr<'t>,
        eager: bool,
        x_n: ExprPtr<'t>,
    },
    ContDefEqBoolTrue {
        orig_x: ExprPtr<'t>,
        orig_y: ExprPtr<'t>,
        eager: bool,
        x_n: ExprPtr<'t>,
        y_n: ExprPtr<'t>,
    },
    ContDefEqCacheFinish {
        x: ExprPtr<'t>,
        y: ExprPtr<'t>,
        eager: bool,
    },
    ContDefEqBody(Box<DefEqBodyState<'t>>),
}

fn push_whnf_trail<'t>(stack: &mut Vec<TcFrame<'t>>, e: ExprPtr<'t>, cheap_proj: bool) {
    if !cheap_proj {
        if let Some(TcFrame::ContWhnfNoUnfoldTrail(trail)) = stack.last_mut() {
            trail.push(e);
        } else {
            let mut trail = AppArgs::new();
            trail.push(e);
            stack.push(TcFrame::ContWhnfNoUnfoldTrail(trail));
        }
    }
}

impl<'p> ExportFile<'p> {
    /// The entry point for checking a declaration `d`.
    pub fn check_declar(&self, d: &Declar<'p>) {
        use Declar::*;
        match d {
            Axiom { .. } => self.with_tc_and_declar(*d.info(), |tc| tc.check_declar_info(d).unwrap()),
            Inductive(..) => self.check_inductive_declar(d),
            Quot { .. } => self.with_ctx(|ctx| crate::quot::check_quot(ctx, d)),
            Definition { val, .. } | Theorem { val, .. } | Opaque { val, .. } =>
                self.with_tc_and_declar(*d.info(), |tc| {
                    tc.check_declar_info(d).unwrap();
                    let inferred_type = tc.infer(*val, crate::tc::InferFlag::Check);
                    tc.assert_def_eq(inferred_type, d.info().ty);
                }),
            Constructor(ctor_data) => {
                self.with_tc_and_declar(*d.info(), |tc| tc.check_declar_info(d).unwrap());
                assert!(self.declars.get(&ctor_data.inductive_name).is_some());
            }
            Recursor(recursor_data) => {
                self.with_tc_and_declar(*d.info(), |tc| tc.check_declar_info(d).unwrap());
                match recursor_data.all_inductives.get(0) {
                    None => self.with_ctx(|ctx| {
                        panic!(
                            "Recursors must be derived from an associated inductive type, but recursor {:?} had none",
                            ctx.debug_print(recursor_data.info.name)
                        )
                    }),
                    Some(ind_name) => match self.declars.get(ind_name) {
                        None => self.with_ctx(|ctx| {
                            panic!(
                                "Recursors must be derived from an associated inductive declaration. Inductive declaration {:?} does not exist",
                                ctx.debug_print(*ind_name)
                            )
                        }),
                        Some(Inductive { .. }) => (),
                        Some(_) => self.with_ctx(|ctx| {
                            panic!(
                                "Recursors must be derived from an associated inductive type. Declaration {:?} is not an inductive type",
                                ctx.debug_print(*ind_name)
                            )
                        }),
                    },
                }
                let recursor_idx = self.declars.get_index_of(&recursor_data.info.name).unwrap();
                for ind_name in recursor_data.all_inductives.iter() {
                    match self.declars.get_index_of(ind_name) {
                        None => self.with_ctx(|ctx| {
                            panic!(
                                "Recursor {:?} references inductive declaration {:?} which does not exist.",
                                ctx.debug_print(recursor_data.info.name),
                                ctx.debug_print(*ind_name)
                            )
                        }),
                        Some(ind_idx) =>
                            if recursor_idx <= ind_idx {
                                self.with_ctx(|ctx| {
                                    panic!(
                                        "Inductive declarations must be exported prior to any derived recursors. ({:?}, {}), ({:?}, {})",
                                        ctx.debug_print(recursor_data.info.name),
                                        recursor_idx,
                                        ctx.debug_print(*ind_name),
                                        ind_idx
                                    )
                                })
                            },
                    }
                }
            }
        }
    }

    /// Check the declaration at export index `idx`, reusing `ws` across declarations and setting
    /// `EnvLimit::ByIndex(idx)` directly.
    pub fn check_declar_at(&self, idx: usize, ws: &mut CheckerWorkspace) {
        use Declar::*;
        let (_, d) = self.declars.get_index(idx).unwrap();
        let limit = EnvLimit::ByIndex(idx);
        match d {
            Axiom { .. } => self.with_workspace(ws, limit, Some(*d.info()), |tc| tc.check_declar_info(d).unwrap()),
            Inductive(..) => self.check_inductive_declar(d),
            Quot { .. } => self.with_ctx(|ctx| crate::quot::check_quot(ctx, d)),
            Definition { val, .. } | Theorem { val, .. } | Opaque { val, .. } => {
                self.with_workspace(ws, limit, Some(*d.info()), |tc| {
                    tc.check_declar_info(d).unwrap();
                    let inferred_type = tc.infer(*val, crate::tc::InferFlag::Check);
                    tc.assert_def_eq(inferred_type, d.info().ty);
                })
            }
            Constructor(ctor_data) => {
                self.with_workspace(ws, limit, Some(*d.info()), |tc| tc.check_declar_info(d).unwrap());
                assert!(self.declars.get(&ctor_data.inductive_name).is_some());
            }
            Recursor(recursor_data) => {
                self.with_workspace(ws, limit, Some(*d.info()), |tc| tc.check_declar_info(d).unwrap());
                match recursor_data.all_inductives.get(0) {
                    None => self.with_ctx(|ctx| {
                        panic!(
                            "Recursors must be derived from an associated inductive type, but recursor {:?} had none",
                            ctx.debug_print(recursor_data.info.name)
                        )
                    }),
                    Some(ind_name) => match self.declars.get(ind_name) {
                        None => self.with_ctx(|ctx| {
                            panic!(
                                "Recursors must be derived from an associated inductive declaration. Inductive declaration {:?} does not exist",
                                ctx.debug_print(*ind_name)
                            )
                        }),
                        Some(Inductive { .. }) => (),
                        Some(_) => self.with_ctx(|ctx| {
                            panic!(
                                "Recursors must be derived from an associated inductive type. Declaration {:?} is not an inductive type",
                                ctx.debug_print(*ind_name)
                            )
                        }),
                    },
                }
                for ind_name in recursor_data.all_inductives.iter() {
                    match self.declars.get_index_of(ind_name) {
                        None => self.with_ctx(|ctx| {
                            panic!(
                                "Recursor {:?} references inductive declaration {:?} which does not exist.",
                                ctx.debug_print(recursor_data.info.name),
                                ctx.debug_print(*ind_name)
                            )
                        }),
                        Some(ind_idx) =>
                            if idx <= ind_idx {
                                self.with_ctx(|ctx| {
                                    panic!(
                                        "Inductive declarations must be exported prior to any derived recursors. ({:?}, {}), ({:?}, {})",
                                        ctx.debug_print(recursor_data.info.name),
                                        idx,
                                        ctx.debug_print(*ind_name),
                                        ind_idx
                                    )
                                })
                            },
                    }
                }
            }
        }
    }

    /// Check all declarations in this export file using a single thread.
    pub fn check_all_declars_serial(&self) {
        let mut ws = self.new_workspace();
        for idx in 0..self.declars.len() {
            self.check_declar_at(idx, &mut ws);
        }
    }

    /// Check all declarations using workers with the configured stack size.
    /// Values of `num_threads` <= 1 run serially in one worker.
    pub fn check_all_declars(&self) {
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        let num_threads = self.config.num_threads.max(1);
        assert!(self.config.stack_size_bytes > 0, "stack_size_bytes must be greater than zero");
        let task_num = AtomicUsize::new(0);
        std::thread::scope(|sco| {
            let mut handles = Vec::new();
            for i in 0..num_threads {
                handles.push(
                    std::thread::Builder::new()
                        .name(format!("thread_{}", i))
                        .stack_size(self.config.stack_size_bytes)
                        .spawn_scoped(sco, || {
                            if num_threads == 1 {
                                self.check_all_declars_serial();
                            } else {
                                loop {
                                    let idx = task_num.fetch_add(1, Relaxed);
                                    if let Some((_, declar)) = self.declars.get_index(idx) {
                                        self.check_declar(declar);
                                    } else {
                                        break;
                                    }
                                }
                            }
                        })
                        .unwrap_or_else(|e| {
                            panic!(
                                "failed to spawn checking thread {} with stack_size_bytes={}: {}",
                                i, self.config.stack_size_bytes, e
                            )
                        }),
                )
            }
            for t in handles {
                if let Err(payload) = t.join() {
                    std::panic::resume_unwind(payload);
                }
            }
        });
    }
}

impl<'x, 't: 'x, 'p: 't> TypeChecker<'x, 't, 'p> {
    pub fn new(dag: &'x mut TcCtx<'t, 'p>, env: &'x Env<'x, 't>, declar_info: Option<DeclarInfo<'t>>) -> Self {
        Self::new_with_workspace(dag, env, declar_info, TcCache::new(), TcPool::new())
    }

    pub(crate) fn new_with_workspace(
        dag: &'x mut TcCtx<'t, 'p>,
        env: &'x Env<'x, 't>,
        declar_info: Option<DeclarInfo<'t>>,
        tc_cache: TcCache<'t>,
        pool: TcPool<'t>,
    ) -> Self {
        assert_eq!(dag.dbj_level_counter, 0);
        Self {
            ctx: dag,
            env,
            tc_cache,
            declar_info,
            eval_stack: pool.eval_stack,
            free_app: pool.free_app,
            free_lam: pool.free_lam,
            free_pi: pool.free_pi,
            free_binder: pool.free_binder,
            free_lazy_delta: pool.free_lazy_delta,
            free_defeq_body: pool.free_defeq_body,
        }
    }

    pub(crate) fn into_workspace(self) -> (TcCache<'t>, TcPool<'t>) {
        (
            self.tc_cache,
            TcPool {
                eval_stack: self.eval_stack,
                free_app: self.free_app,
                free_lam: self.free_lam,
                free_pi: self.free_pi,
                free_binder: self.free_binder,
                free_lazy_delta: self.free_lazy_delta,
                free_defeq_body: self.free_defeq_body,
            },
        )
    }

    #[inline]
    fn alloc_app_state(
        &mut self,
        fun: ExprPtr<'t>,
        args: AppArgs<'t>,
        flag: InferFlag,
    ) -> Box<InferAppState<'t>> {
        if let Some(mut b) = self.free_app.pop() {
            b.fun = fun;
            b.args = args;
            b.ctx.clear();
            b.flag = flag;
            b.phase = InferAppPhase::InferFun;
            b
        } else {
            Box::new(InferAppState {
                fun,
                args,
                ctx: AppArgs::new(),
                flag,
                phase: InferAppPhase::InferFun,
            })
        }
    }

    #[inline]
    fn alloc_lam_state(
        &mut self,
        cursor: ExprPtr<'t>,
        start_pos: u16,
        flag: InferFlag,
    ) -> Box<InferLambdaState<'t>> {
        if let Some(mut b) = self.free_lam.pop() {
            b.cursor = cursor;
            b.locals.clear();
            b.start_pos = start_pos;
            b.flag = flag;
            b.pending_binder = None;
            b
        } else {
            Box::new(InferLambdaState {
                cursor,
                locals: AppArgs::new(),
                start_pos,
                flag,
                pending_binder: None,
            })
        }
    }

    #[inline]
    fn alloc_pi_state(
        &mut self,
        cursor: ExprPtr<'t>,
        c0: u16,
        flag: InferFlag,
    ) -> Box<InferPiState<'t>> {
        if let Some(mut b) = self.free_pi.pop() {
            b.cursor = cursor;
            b.universes.clear();
            b.locals.clear();
            b.c0 = c0;
            b.flag = flag;
            b.pending_binder = None;
            b
        } else {
            Box::new(InferPiState {
                cursor,
                universes: InlineLevels::new(),
                locals: AppArgs::new(),
                c0,
                flag,
                pending_binder: None,
            })
        }
    }

    #[inline]
    fn alloc_binder_state(&mut self, x: ExprPtr<'t>, y: ExprPtr<'t>) -> Box<DefEqBinderState<'t>> {
        if let Some(mut b) = self.free_binder.pop() {
            b.x = x;
            b.y = y;
            b.locals.clear();
            b.pending_local = None;
            b
        } else {
            Box::new(DefEqBinderState {
                x,
                y,
                locals: AppArgs::new(),
                pending_local: None,
            })
        }
    }

    #[inline]
    fn alloc_lazy_delta_state(
        &mut self,
        x: ExprPtr<'t>,
        y: ExprPtr<'t>,
        phase: LazyDeltaPhase<'t>,
    ) -> Box<LazyDeltaState<'t>> {
        if let Some(mut b) = self.free_lazy_delta.pop() {
            b.x = x;
            b.y = y;
            b.phase = phase;
            b
        } else {
            Box::new(LazyDeltaState { x, y, phase })
        }
    }

    #[inline]
    fn alloc_defeq_body_state(
        &mut self,
        x_n: ExprPtr<'t>,
        y_n: ExprPtr<'t>,
    ) -> Box<DefEqBodyState<'t>> {
        if let Some(mut b) = self.free_defeq_body.pop() {
            b.x_n = x_n;
            b.y_n = y_n;
            b.phase = DefEqBodyPhase::ProofIrrelInferX;
            b
        } else {
            Box::new(DefEqBodyState {
                x_n,
                y_n,
                phase: DefEqBodyPhase::ProofIrrelInferX,
            })
        }
    }

    pub(crate) fn check_declar_info(&mut self, d: &Declar<'t>) -> Result<(), Box<dyn Error>> {
        use crate::util::FxHashSet;
        let info = d.info();
        assert!(self.ctx.no_dupes_all_params(info.uparams));
        {
            let used_levels = self.ctx.collect_uparams(info.ty);
            let declar_uparams = self
                .ctx
                .read_levels_slice(info.uparams)
                .iter()
                .copied()
                .collect::<FxHashSet<_>>();
            assert!(used_levels.is_subset(&declar_uparams));
        }
        assert!(!self.ctx.has_fvars(info.ty));
        let inferred_type = self.infer(info.ty, Check);
        let sort = self.ensure_sort(inferred_type);

        if let Declar::Theorem { .. } = d {
            if !self.ctx.is_zero(sort) {
                return Err(Box::<dyn Error>::from(format!(
                    "Theorem type for {:?} must be `Prop` (sort 0); found type {:?}",
                    self.ctx.debug_print(info.name),
                    self.ctx.debug_print(sort)
                )));
            }
        }
        Ok(())
    }

    fn infer_const(&mut self, c_name: NamePtr<'t>, c_uparams: LevelsPtr<'t>, flag: InferFlag) -> ExprPtr<'t> {
        if let Some(declar_info) = self.env.get_declar(&c_name).map(|x| x.info()).cloned() {
            if let (Check, Some(this_declar_info)) = (flag, self.declar_info) {
                let slice = self.ctx.read_levels_slice(c_uparams);
                for &c_uparam in slice {
                    assert!(self.ctx.all_uparams_defined(c_uparam, this_declar_info.uparams))
                }
            }
            self.ctx.subst_declar_info_levels(declar_info, c_uparams)
        } else if let Some(parent_declar_info) = self.declar_info {
            panic!(
                "infer_const: declaration {:?} depends on {:?} which was not found in the environment",
                self.ctx.debug_print(parent_declar_info.name),
                self.ctx.debug_print(c_name)
            )
        } else {
            panic!("infer_const: declaration {:?} was not found in the environment", self.ctx.debug_print(c_name))
        }
    }

    fn infer_sort(&mut self, l: LevelPtr<'t>, flag: InferFlag) -> ExprPtr<'t> {
        if let (Check, Some(declar_info)) = (flag, self.declar_info) {
            assert!(self.ctx.all_uparams_defined(l, declar_info.uparams))
        }
        let out = self.ctx.succ(l);
        self.ctx.mk_sort(out)
    }

    fn store_infer_cache(&mut self, e: ExprPtr<'t>, flag: InferFlag, r: ExprPtr<'t>) {
        match flag {
            InferFlag::InferOnly => {
                self.tc_cache.infer_cache_no_check.insert(e, r);
            }
            InferFlag::Check => {
                self.tc_cache.infer_cache_check.insert(e, r);
            }
        }
    }

    fn get_rec_rule(&self, rec_rules: &[RecRule<'t>], major_const: ExprPtr<'t>) -> Option<RecRule<'t>> {
        if let Const { name: major_ctor_name, .. } = self.ctx.read_expr(major_const) {
            for r @ RecRule { ctor_name, .. } in rec_rules.iter().copied() {
                if ctor_name == major_ctor_name {
                    return Some(r);
                }
            }
        }
        None
    }

    fn expand_eta_struct_aux(&mut self, e_type: ExprPtr<'t>, e: ExprPtr<'t>) -> Option<ExprPtr<'t>> {
        let (_f, c_name, c_levels, args) = self.ctx.unfold_const_apps(e_type)?;
        let InductiveData { all_ctor_names, .. } = self.env.get_structure(&c_name, false)?;
        let ctor_name0 = all_ctor_names.first().copied()?;
        let ConstructorData { num_params, num_fields, .. } = self.env.get_constructor(&ctor_name0).unwrap();
        let mut out = self.ctx.mk_const(ctor_name0, c_levels);
        for i in 0..((*num_params) as usize) {
            out = self.ctx.mk_app(out, args[i]);
        }
        for i in 0..((*num_fields) as usize) {
            let proj = self.ctx.mk_proj(c_name, i, e);
            out = self.ctx.mk_app(out, proj);
        }
        Some(out)
    }

    fn mk_nullary_ctor(&mut self, e: ExprPtr<'t>, num_params: usize) -> Option<ExprPtr<'t>> {
        let (_fun, name, levels, args) = self.ctx.unfold_const_apps(e)?;
        let InductiveData { all_ctor_names, .. } = self.env.get_inductive(&name)?;
        let ctor_name = all_ctor_names[0];
        let new_const = self.ctx.mk_const(ctor_name, levels);
        let args = args.into_iter().take(num_params);
        Some(self.ctx.foldl_apps(new_const, args))
    }

    fn is_ctor_app(&self, e: ExprPtr<'t>) -> Option<NamePtr<'t>> {
        if let Const { name, .. } = self.ctx.read_expr(self.ctx.unfold_apps_fun(e)) {
            if let Some(Declar::Constructor { .. }) = self.env.get_declar(&name) {
                return Some(name);
            }
        }
        None
    }

    fn reduce_proj_core_sync(&self, ty_name: NamePtr<'t>, idx: usize, structure: ExprPtr<'t>) -> Option<ExprPtr<'t>> {
        let (_, name, _, args) = self.ctx.unfold_const_apps(structure)?;
        let ConstructorData { inductive_name, num_params, .. } = self.env.get_constructor(&name)?;
        if *inductive_name != ty_name {
            return None;
        }
        let i = (*num_params as usize) + idx;
        args.get(i).copied()
    }

    fn finish_nat_bin(&mut self, x_whnf: ExprPtr<'t>, y_whnf: ExprPtr<'t>, op: NatBinOp) -> Option<ExprPtr<'t>> {
        use NatBinOp::*;
        let arg1 = self.ctx.get_bignum_from_expr(x_whnf)?;
        let arg2 = self.ctx.get_bignum_from_expr(y_whnf)?;
        match op {
            Add => self.ctx.mk_nat_lit_quick(arg1 + arg2),
            Sub => self.ctx.mk_nat_lit_quick(nat_sub(arg1, arg2)),
            Mul => self.ctx.mk_nat_lit_quick(arg1 * arg2),
            Pow => self.ctx.mk_nat_lit_quick(arg1.pow(arg2)),
            Div => self.ctx.mk_nat_lit_quick(nat_div(arg1, arg2)),
            Mod => self.ctx.mk_nat_lit_quick(nat_mod(arg1, arg2)),
            Gcd => self.ctx.mk_nat_lit_quick(nat_gcd(&arg1, &arg2)),
            LAnd => self.ctx.mk_nat_lit_quick(nat_land(arg1, arg2)),
            LOr => self.ctx.mk_nat_lit_quick(nat_lor(arg1, arg2)),
            XOr => self.ctx.mk_nat_lit_quick(nat_xor(&arg1, &arg2)),
            Shl => self.ctx.mk_nat_lit_quick(nat_shl(arg1, arg2)),
            Shr => self.ctx.mk_nat_lit_quick(nat_shr(arg1, arg2)),
            Beq => self.ctx.bool_to_expr(arg1 == arg2),
            Ble => self.ctx.bool_to_expr(arg1 <= arg2),
        }
    }

    fn nat_bin_op_of(&self, name: NamePtr<'t>) -> Option<NatBinOp> {
        let nc = &self.ctx.export_file.name_cache;
        let s = Some(name);
        if s == nc.nat_add {
            Some(NatBinOp::Add)
        } else if s == nc.nat_sub {
            Some(NatBinOp::Sub)
        } else if s == nc.nat_mul {
            Some(NatBinOp::Mul)
        } else if s == nc.nat_pow {
            Some(NatBinOp::Pow)
        } else if s == nc.nat_mod {
            Some(NatBinOp::Mod)
        } else if s == nc.nat_div {
            Some(NatBinOp::Div)
        } else if s == nc.nat_beq {
            Some(NatBinOp::Beq)
        } else if s == nc.nat_ble {
            Some(NatBinOp::Ble)
        } else if s == nc.nat_land {
            Some(NatBinOp::LAnd)
        } else if s == nc.nat_lor {
            Some(NatBinOp::LOr)
        } else if s == nc.nat_xor {
            Some(NatBinOp::XOr)
        } else if s == nc.nat_gcd {
            Some(NatBinOp::Gcd)
        } else if s == nc.nat_shl {
            Some(NatBinOp::Shl)
        } else if s == nc.nat_shr {
            Some(NatBinOp::Shr)
        } else {
            None
        }
    }

    /// Fast allocation-free head check before unfolding apps in `try_reduce_nat`.
    fn can_try_reduce_nat(&self, e: ExprPtr<'t>) -> bool {
        if !self.ctx.export_file.config.nat_extension {
            return false;
        }
        if !matches!(self.ctx.read_expr(e), App { .. }) {
            return false;
        }
        let head = self.ctx.unfold_apps_fun(e);
        match self.ctx.read_expr(head) {
            Const { name, .. } => {
                Some(name) == self.ctx.export_file.name_cache.nat_succ || self.nat_bin_op_of(name).is_some()
            }
            _ => false,
        }
    }

    fn get_applied_def(&self, e: ExprPtr<'t>) -> Option<(NamePtr<'t>, ReducibilityHint)> {
        if let Const { name, .. } = self.ctx.read_expr(self.ctx.unfold_apps_fun(e)) {
            if let Some(Declar::Definition { info, hint, .. }) = self.env.get_declar(&name) {
                return Some((info.name, *hint));
            } else if let Some(Declar::Theorem { info, .. }) = self.env.get_declar(&name) {
                return Some((info.name, ReducibilityHint::Opaque));
            }
        }
        None
    }

    fn unfold_def(&mut self, e: ExprPtr<'t>) -> Option<ExprPtr<'t>> {
        let (fun, args) = self.ctx.unfold_apps(e);
        let (name, levels) = self.ctx.try_const_info(fun)?;
        let (def_uparams, def_value) = self.env.get_declar_val(&name)?;
        if self.ctx.read_levels_slice(levels).len() == self.ctx.read_levels_slice(def_uparams).len() {
            let def_val = self.ctx.subst_expr_levels(def_value, def_uparams, levels);
            Some(self.ctx.foldl_apps(def_val, args.into_iter()))
        } else {
            None
        }
    }

    fn def_eq_const(&mut self, x: ExprPtr<'t>, y: ExprPtr<'t>) -> bool {
        match self.ctx.read_expr_pair(x, y) {
            (Const { name: x_name, levels: x_levels, .. }, Const { name: y_name, levels: y_levels, .. }) =>
                x_name == y_name && self.ctx.eq_antisymm_many(x_levels, y_levels),
            _ => false,
        }
    }

    fn def_eq_sort(&mut self, x: ExprPtr<'t>, y: ExprPtr<'t>) -> Option<bool> {
        match self.ctx.read_expr_pair(x, y) {
            (Sort { level: l, .. }, Sort { level: r, .. }) => Some(self.ctx.eq_antisymm(l, r)),
            _ => None,
        }
    }

    fn is_binder_pair(&self, x: ExprPtr<'t>, y: ExprPtr<'t>) -> bool {
        matches!(self.ctx.read_expr_pair(x, y), (Pi { .. }, Pi { .. }) | (Lambda { .. }, Lambda { .. }))
    }

    /// Non-recursive prefix of `def_eq_quick_check` (excludes `def_eq_binder_multi`).
    fn def_eq_quick_check_sync(&mut self, x: ExprPtr<'t>, y: ExprPtr<'t>) -> Option<bool> {
        if x == y {
            return Some(true);
        }
        if self.tc_cache.eq_cache.contains(&SortedPair::new(x, y)) {
            return Some(true);
        }
        if self.ctx.alpha_eq(x, y) {
            self.tc_cache.eq_cache.insert(SortedPair::new(x, y));
            return Some(true);
        }
        if let Some(r) = self.def_eq_sort(x, y) {
            return Some(r);
        }
        None
    }

    fn failure_cache_contains(&self, x: ExprPtr<'t>, y: ExprPtr<'t>) -> bool {
        self.tc_cache.congr_fail_cache.contains(&SortedPair::new(x, y))
    }

    fn failure_cache_insert(&mut self, x: ExprPtr<'t>, y: ExprPtr<'t>) {
        self.tc_cache.congr_fail_cache.insert(SortedPair::new(x, y));
    }

    fn eta_struct_candidate(&self, y: ExprPtr<'t>) -> Option<(NamePtr<'t>, usize, AppArgs<'t>)> {
        let (_, name, _, args) = self.ctx.unfold_const_apps(y)?;
        let ConstructorData { inductive_name, num_params, num_fields, .. } = self.env.get_constructor(&name)?;
        if args.len() == (*num_params + *num_fields) as usize && self.env.can_be_struct(inductive_name) {
            Some((*inductive_name, *num_params as usize, args))
        } else {
            None
        }
    }

    fn str_lit_expansion_candidate(&mut self, x: ExprPtr<'t>, y: ExprPtr<'t>) -> Option<ExprPtr<'t>> {
        if !self.ctx.export_file.config.string_extension {
            return None;
        }
        if let (StringLit { ptr, .. }, App { fun, .. }) = self.ctx.read_expr_pair(x, y) {
            if let Some((name, _levels)) = self.ctx.try_const_info(fun) {
                if Some(name) == self.ctx.export_file.name_cache.string_of_list {
                    return self.ctx.str_lit_to_constructor(ptr);
                }
            }
        }
        None
    }

    // -------------------------------------------------------------------------
    // Public / crate entry points (all routed through unified heap-stack `eval`)
    // -------------------------------------------------------------------------

    pub(crate) fn infer(&mut self, e: ExprPtr<'t>, flag: InferFlag) -> ExprPtr<'t> {
        match self.eval(TcFrame::CallInfer(e, flag)) {
            TcRet::Expr(r) => r,
            _ => unreachable!(),
        }
    }

    pub fn whnf(&mut self, e: ExprPtr<'t>) -> ExprPtr<'t> {
        match self.eval(TcFrame::CallWhnf(e)) {
            TcRet::Expr(r) => r,
            _ => unreachable!(),
        }
    }

    pub fn whnf_no_unfolding(&mut self, e: ExprPtr<'t>) -> ExprPtr<'t> {
        match self.eval(TcFrame::CallWhnfNoUnfold { e, cheap_proj: false }) {
            TcRet::Expr(r) => r,
            _ => unreachable!(),
        }
    }

    #[allow(dead_code)]
    pub(crate) fn try_reduce_nat(&mut self, e: ExprPtr<'t>) -> Option<ExprPtr<'t>> {
        match self.eval(TcFrame::CallTryReduceNat(e)) {
            TcRet::OptExpr(r) => r,
            _ => unreachable!(),
        }
    }

    pub fn def_eq(&mut self, x: ExprPtr<'t>, y: ExprPtr<'t>) -> bool {
        match self.eval(TcFrame::CallDefEq(x, y)) {
            TcRet::Bool(r) => r,
            _ => unreachable!(),
        }
    }

    pub fn assert_def_eq(&mut self, u: ExprPtr<'t>, v: ExprPtr<'t>) {
        assert!(self.def_eq(u, v))
    }

    pub(crate) fn infer_then_whnf(&mut self, e: ExprPtr<'t>, flag: InferFlag) -> ExprPtr<'t> {
        match self.eval(TcFrame::CallInferThenWhnf(e, flag)) {
            TcRet::Expr(r) => r,
            _ => unreachable!(),
        }
    }

    pub(crate) fn ensure_infers_as_sort(&mut self, e: ExprPtr<'t>) -> LevelPtr<'t> {
        let infd = self.infer(e, Check);
        self.ensure_sort(infd)
    }

    pub(crate) fn ensure_sort(&mut self, e: ExprPtr<'t>) -> LevelPtr<'t> {
        if let Sort { level, .. } = self.ctx.read_expr(e) {
            return level;
        }
        let whnfd = self.whnf(e);
        match self.ctx.read_expr(whnfd) {
            Sort { level, .. } => level,
            _ => panic!("ensur_sort could not produce a sort"),
        }
    }

    #[allow(dead_code)]
    pub(crate) fn infer_sort_of(&mut self, e: ExprPtr<'t>, flag: InferFlag) -> LevelPtr<'t> {
        match self.eval(TcFrame::CallInferSortOf(e, flag, "infer_sort_of could not infer a sort")) {
            TcRet::Level(l) => l,
            _ => unreachable!(),
        }
    }

    pub fn is_prop(&mut self, e: ExprPtr<'t>) -> (bool, ExprPtr<'t>) {
        let ty = self.infer_then_whnf(e, InferOnly);
        match self.ctx.read_expr(ty) {
            Sort { level, .. } => (self.ctx.is_zero(level), ty),
            _ => panic!("expected a sort"),
        }
    }

    pub fn may_be_prop(&mut self, e: ExprPtr<'t>) -> (bool, ExprPtr<'t>) {
        let ty = self.infer_then_whnf(e, InferOnly);
        match self.ctx.read_expr(ty) {
            Sort { level, .. } => (self.ctx.may_be_prop(level), ty),
            _ => panic!("expected a sort"),
        }
    }

    pub fn is_proof(&mut self, e: ExprPtr<'t>) -> (bool, ExprPtr<'t>) {
        let infd = self.infer(e, InferOnly);
        (self.is_prop(infd).0, infd)
    }

    pub fn reduce_quot(&mut self, c_name: NamePtr<'t>, args: &[ExprPtr<'t>]) -> Option<ExprPtr<'t>> {
        if !matches!(self.env.get_declar(&c_name), Some(Declar::Quot { .. })) {
            return None;
        }
        let (qmk, rest_idx) = if Some(c_name) == self.ctx.export_file.name_cache.quot_lift {
            let qmk = args.get(5).copied()?;
            (self.whnf(qmk), 6)
        } else if Some(c_name) == self.ctx.export_file.name_cache.quot_ind {
            let qmk = args.get(4).copied()?;
            (self.whnf(qmk), 5)
        } else {
            return None;
        };
        {
            let (qmk_const, qmk_args) = self.ctx.unfold_apps(qmk);
            match self.ctx.read_expr(qmk_const) {
                Const { name, .. } if Some(name) == self.ctx.export_file.name_cache.quot_mk && qmk_args.len() == 3 => (),
                _ => return None,
            };
        }
        let f = args.get(3).copied()?;
        let appd = match self.ctx.read_expr(qmk) {
            App { arg, .. } => self.ctx.mk_app(f, arg),
            _ => panic!("Quot iota"),
        };
        Some(self.ctx.foldl_apps(appd, args.iter().copied().skip(rest_idx)))
    }

    // -------------------------------------------------------------------------
    // Unified iterative trampoline (`O(1)` Rust call stack)
    // -------------------------------------------------------------------------

    fn eval(&mut self, root: TcFrame<'t>) -> TcRet<'t> {
        let mut stack = std::mem::take(&mut self.eval_stack);
        stack.clear();
        stack.push(root);
        let mut ret: Option<TcRet<'t>> = None;

        while let Some(frame) = stack.pop() {
            #[cfg(feature = "lookups")]
            crate::lookup::note_step();
            if let Some(val) = ret.take() {
                match frame {
                    TcFrame::ContWhnfAfterInfer => {
                        let TcRet::Expr(ty) = val else { unreachable!() };
                        stack.push(TcFrame::CallWhnf(ty));
                    }
                    TcFrame::ContEnsureSort(msg) => {
                        let TcRet::Expr(whnfd) = val else { unreachable!() };
                        match self.ctx.read_expr(whnfd) {
                            Sort { level, .. } => ret = Some(TcRet::Level(level)),
                            _ => panic!("{}", msg),
                        }
                    }
                    TcFrame::ContBoolToDelta => {
                        let TcRet::Bool(b) = val else { unreachable!() };
                        ret = Some(TcRet::Delta(FoundEqResult(b)));
                    }

                    // ---- Whnf continuations ----
                    TcFrame::ContWhnfAfterNoUnfold { orig } => {
                        let TcRet::Expr(whnfd) = val else { unreachable!() };
                        if self.can_try_reduce_nat(whnfd) {
                            stack.push(TcFrame::ContWhnfAfterNat { orig, whnfd });
                            stack.push(TcFrame::CallTryReduceNat(whnfd));
                        } else if let Some(next_term) = self.unfold_def(whnfd) {
                            stack.push(TcFrame::ContWhnfAfterNoUnfold { orig });
                            stack.push(TcFrame::CallWhnfNoUnfold { e: next_term, cheap_proj: false });
                        } else {
                            self.tc_cache.whnf_cache.insert(orig, whnfd);
                            ret = Some(TcRet::Expr(whnfd));
                        }
                    }
                    TcFrame::ContWhnfAfterNat { orig, whnfd } => {
                        let TcRet::OptExpr(opt_nat) = val else { unreachable!() };
                        if let Some(reduce_nat_ok) = opt_nat {
                            stack.push(TcFrame::ContWhnfAfterNoUnfold { orig });
                            stack.push(TcFrame::CallWhnfNoUnfold { e: reduce_nat_ok, cheap_proj: false });
                        } else if let Some(next_term) = self.unfold_def(whnfd) {
                            stack.push(TcFrame::ContWhnfAfterNoUnfold { orig });
                            stack.push(TcFrame::CallWhnfNoUnfold { e: next_term, cheap_proj: false });
                        } else {
                            self.tc_cache.whnf_cache.insert(orig, whnfd);
                            ret = Some(TcRet::Expr(whnfd));
                        }
                    }

                    // ---- Nat & ProjCore continuations ----
                    TcFrame::ContNatSuccAfterWhnf => {
                        let TcRet::Expr(v_expr) = val else { unreachable!() };
                        ret = Some(TcRet::OptExpr(self.ctx.get_bignum_succ_from_expr(v_expr)));
                    }
                    TcFrame::ContNatBinAfterLhs { y, op } => {
                        let TcRet::Expr(x_whnf) = val else { unreachable!() };
                        if self.ctx.get_bignum_from_expr(x_whnf).is_none() {
                            ret = Some(TcRet::OptExpr(None));
                        } else {
                            stack.push(TcFrame::ContNatBinAfterRhs { x_whnf, op });
                            stack.push(TcFrame::CallWhnf(y));
                        }
                    }
                    TcFrame::ContNatBinAfterRhs { x_whnf, op } => {
                        let TcRet::Expr(y_whnf) = val else { unreachable!() };
                        ret = Some(TcRet::OptExpr(self.finish_nat_bin(x_whnf, y_whnf, op)));
                    }
                    TcFrame::ContReduceProjCoreAfterStr { ty_name, idx } => {
                        let TcRet::Expr(s_whnf) = val else { unreachable!() };
                        ret = Some(TcRet::OptExpr(self.reduce_proj_core_sync(ty_name, idx, s_whnf)));
                    }

                    // ---- WhnfNoUnfold continuations ----
                    TcFrame::ContWhnfNoUnfoldTrail(trail) => {
                        let TcRet::Expr(eprime) = val else { unreachable!() };
                        for prev in trail {
                            self.tc_cache.whnf_no_unfolding_cache.insert(prev, eprime);
                        }
                        ret = Some(TcRet::Expr(eprime));
                    }
                    TcFrame::ContWhnfProjAfterStruct { orig_e, e_fun, ty_name, idx, cheap_proj } => {
                        let TcRet::Expr(struct_whnf) = val else { unreachable!() };
                        stack.push(TcFrame::ContWhnfProjAfterCore { orig_e, e_fun, cheap_proj });
                        stack.push(TcFrame::CallReduceProjCore { ty_name, idx, structure: struct_whnf });
                    }
                    TcFrame::ContWhnfProjAfterCore { orig_e, e_fun, cheap_proj } => {
                        let TcRet::OptExpr(opt_proj) = val else { unreachable!() };
                        if let Some(proj_val) = opt_proj {
                            let next = if orig_e == e_fun {
                                proj_val
                            } else {
                                let (_, args) = self.ctx.unfold_apps(orig_e);
                                self.ctx.foldl_apps(proj_val, args.into_iter())
                            };
                            push_whnf_trail(&mut stack, orig_e, cheap_proj);
                            stack.push(TcFrame::CallWhnfNoUnfold { e: next, cheap_proj });
                        } else {
                            ret = Some(TcRet::Expr(orig_e));
                        }
                    }
                    TcFrame::ContWhnfQuotAfterWhnf { orig_e, rest_idx, cheap_proj } => {
                        let TcRet::Expr(qmk) = val else { unreachable!() };
                        let (qmk_const, qmk_args) = self.ctx.unfold_apps(qmk);
                        let is_qmk = matches!(
                            self.ctx.read_expr(qmk_const),
                            Const { name, .. }
                                if Some(name) == self.ctx.export_file.name_cache.quot_mk && qmk_args.len() == 3
                        );
                        if !is_qmk {
                            ret = Some(TcRet::Expr(orig_e));
                        } else {
                            let (_, args) = self.ctx.unfold_apps(orig_e);
                            if let Some(&f) = args.get(3) {
                                let appd = match self.ctx.read_expr(qmk) {
                                    App { arg, .. } => self.ctx.mk_app(f, arg),
                                    _ => panic!("Quot iota"),
                                };
                                let reduced = self.ctx.foldl_apps(appd, args.into_iter().skip(rest_idx));
                                push_whnf_trail(&mut stack, orig_e, cheap_proj);
                                stack.push(TcFrame::CallWhnfNoUnfold { e: reduced, cheap_proj });
                            } else {
                                ret = Some(TcRet::Expr(orig_e));
                            }
                        }
                    }
                    TcFrame::ContWhnfRec(state) => {
                        self.step_whnf_rec(&mut stack, &mut ret, state, val);
                    }

                    // ---- Infer continuations ----
                    TcFrame::ContInferCache { e, flag } => {
                        let TcRet::Expr(r) = val else { unreachable!() };
                        self.store_infer_cache(e, flag, r);
                        ret = Some(TcRet::Expr(r));
                    }
                    TcFrame::ContInferApp(state) => {
                        self.resume_infer_app(&mut stack, &mut ret, state, val);
                    }
                    TcFrame::ContInferLambda(mut state) => {
                        let TcRet::Level(_) = val else { unreachable!() };
                        let (bn, bs, bt) = state.pending_binder.take().unwrap();
                        state.locals.push(self.ctx.mk_dbj_level(bn, bs, bt));
                        self.drive_infer_lambda(&mut stack, state);
                    }
                    TcFrame::ContInferLambdaFinish(mut state) => {
                        let TcRet::Expr(infd) = val else { unreachable!() };
                        let infd = self.ctx.cheap_beta_reduce(infd);
                        let mut abstrd = self.ctx.abstr_levels(infd, state.start_pos);
                        while let Some(local) = state.locals.pop() {
                            match self.ctx.read_expr(local) {
                                Local { binder_name, binder_style, binder_type, .. } => {
                                    self.ctx.replace_dbj_level(local);
                                    let t = self.ctx.abstr_levels(binder_type, state.start_pos);
                                    abstrd = self.ctx.mk_pi(binder_name, binder_style, t, abstrd);
                                }
                                _ => panic!(),
                            }
                        }
                        self.free_lam.push(state);
                        ret = Some(TcRet::Expr(abstrd));
                    }
                    TcFrame::ContInferPi(mut state) => {
                        let TcRet::Level(dom_univ) = val else { unreachable!() };
                        let (bn, bs, bt) = state.pending_binder.take().unwrap();
                        state.universes.push(dom_univ);
                        state.locals.push(self.ctx.mk_dbj_level(bn, bs, bt));
                        self.drive_infer_pi(&mut stack, state);
                    }
                    TcFrame::ContInferPiFinish(mut state) => {
                        let TcRet::Level(mut infd) = val else { unreachable!() };
                        while let (Some(universe), Some(local)) = (state.universes.pop(), state.locals.pop()) {
                            infd = self.ctx.imax(universe, infd);
                            self.ctx.replace_dbj_level(local);
                        }
                        assert_eq!(state.c0, self.ctx.dbj_level_counter);
                        self.free_pi.push(state);
                        ret = Some(TcRet::Expr(self.ctx.mk_sort(infd)));
                    }
                    TcFrame::ContInferLetAfterSort { binder_name, binder_type, val: let_val, body, flag } => {
                        let TcRet::Level(_) = val else { unreachable!() };
                        stack.push(TcFrame::ContInferLetAfterVal {
                            binder_name,
                            binder_type,
                            val: let_val,
                            body,
                            flag,
                        });
                        stack.push(TcFrame::CallInfer(let_val, flag));
                    }
                    TcFrame::ContInferLetAfterVal { binder_name, binder_type, val: let_val, body, flag } => {
                        let TcRet::Expr(val_ty) = val else { unreachable!() };
                        stack.push(TcFrame::ContInferLetAfterEq { binder_name, binder_type, val: let_val, body, flag });
                        stack.push(TcFrame::CallDefEq(val_ty, binder_type));
                    }
                    TcFrame::ContInferLetAfterEq { binder_name, binder_type, val: let_val, body, flag } => {
                        let TcRet::Bool(ok) = val else { unreachable!() };
                        assert!(ok);
                        self.open_let(&mut stack, binder_name, binder_type, let_val, body, flag);
                    }
                    TcFrame::ContInferLetFinish { local, start_pos } => {
                        let TcRet::Expr(infd) = val else { unreachable!() };
                        // Lean's `infer_let`: `cheap_beta_reduce`, then `mk_pi(fvars, r, remove_dead_let)`,
                        // which keeps the `let` only when the body's type mentions the variable.
                        let r = self.ctx.cheap_beta_reduce(infd);
                        let abstrd = self.ctx.abstr_levels(r, start_pos);
                        self.ctx.replace_dbj_level(local);
                        let LetLocal { binder_name, binder_type, val: let_val, .. } = self.ctx.read_expr(local) else {
                            unreachable!()
                        };
                        let out = if self.ctx.num_loose_bvars(abstrd) == 0 {
                            r
                        } else {
                            self.ctx.mk_let(binder_name, binder_type, let_val, abstrd, false)
                        };
                        ret = Some(TcRet::Expr(out));
                    }
                    TcFrame::ContInferProj(state) => {
                        self.resume_infer_proj(&mut stack, &mut ret, state, val);
                    }

                    // ---- DefEq & LazyDelta continuations ----
                    TcFrame::ContDefEqBinder(mut state) => {
                        let TcRet::Bool(eq) = val else { unreachable!() };
                        if eq {
                            let (bn, bs, t1) = state.pending_local.take().unwrap();
                            state.locals.push(self.ctx.mk_dbj_level(bn, bs, t1));
                            self.drive_def_eq_binder(&mut stack, state);
                        } else {
                            self.ctx.dbj_level_counter -= u16::try_from(state.locals.len()).unwrap();
                            state.locals.clear();
                            self.free_binder.push(state);
                            ret = Some(TcRet::Bool(false));
                        }
                    }
                    TcFrame::ContDefEqBinderCleanup { num_locals } => {
                        let TcRet::Bool(r) = val else { unreachable!() };
                        self.ctx.dbj_level_counter -= num_locals;
                        ret = Some(TcRet::Bool(r));
                    }
                    TcFrame::ContLazyDelta(state) => {
                        self.resume_lazy_delta(&mut stack, &mut ret, state, val);
                    }
                    TcFrame::ContDefEqCheapWhnfX { orig_x, orig_y, eager } => {
                        let TcRet::Expr(x_n) = val else { unreachable!() };
                        stack.push(TcFrame::ContDefEqCheapWhnfY { orig_x, orig_y, eager, x_n });
                        stack.push(TcFrame::CallWhnfNoUnfold { e: orig_y, cheap_proj: true });
                    }
                    TcFrame::ContDefEqCheapWhnfY { orig_x, orig_y, eager, x_n } => {
                        let TcRet::Expr(y_n) = val else { unreachable!() };
                        if ((!self.ctx.has_fvars(x_n)) || self.ctx.eager_mode) && Some(y_n) == self.ctx.c_bool_true() {
                            stack.push(TcFrame::ContDefEqBoolTrue { orig_x, orig_y, eager, x_n, y_n });
                            stack.push(TcFrame::CallWhnf(x_n));
                        } else {
                            self.after_def_eq_bool_true(&mut stack, &mut ret, orig_x, orig_y, eager, x_n, y_n);
                        }
                    }
                    TcFrame::ContDefEqBoolTrue { orig_x, orig_y, eager, x_n, y_n } => {
                        let TcRet::Expr(x_nn) = val else { unreachable!() };
                        if Some(x_nn) == self.ctx.c_bool_true() {
                            ret = Some(TcRet::Bool(true));
                        } else {
                            self.after_def_eq_bool_true(&mut stack, &mut ret, orig_x, orig_y, eager, x_n, y_n);
                        }
                    }
                    TcFrame::ContDefEqCacheFinish { x, y, eager } => {
                        let TcRet::Bool(result) = val else { unreachable!() };
                        if result {
                            self.tc_cache.eq_cache.insert(SortedPair::new(x, y));
                        } else {
                            let key = pack_expr_pair(x, y);
                            if eager {
                                self.tc_cache.defeq_fail_eager_cache.insert(key);
                            } else {
                                self.tc_cache.defeq_fail_cache.insert(key);
                            }
                        }
                        ret = Some(TcRet::Bool(result));
                    }
                    TcFrame::ContDefEqBody(state) => {
                        self.resume_def_eq_body(&mut stack, &mut ret, state, val);
                    }

                    // Call frames should never be popped while `ret` is `Some`
                    TcFrame::CallInfer(..)
                    | TcFrame::CallWhnf(..)
                    | TcFrame::CallWhnfNoUnfold { .. }
                    | TcFrame::CallTryReduceNat(..)
                    | TcFrame::CallReduceProjCore { .. }
                    | TcFrame::CallInferThenWhnf(..)
                    | TcFrame::CallInferSortOf(..)
                    | TcFrame::CallDefEq(..)
                    | TcFrame::CallDefEqBinder(..)
                    | TcFrame::CallLazyDeltaStep(..) => unreachable!(),
                }
            } else {
                match frame {
                    TcFrame::CallInferThenWhnf(e, flag) => {
                        stack.push(TcFrame::ContWhnfAfterInfer);
                        stack.push(TcFrame::CallInfer(e, flag));
                    }
                    TcFrame::CallInferSortOf(e, flag, msg) => {
                        stack.push(TcFrame::ContEnsureSort(msg));
                        stack.push(TcFrame::CallInferThenWhnf(e, flag));
                    }

                    TcFrame::CallWhnf(e) => {
                        if matches!(self.ctx.read_expr(e), NatLit { .. } | StringLit { .. }) {
                            ret = Some(TcRet::Expr(e));
                        } else if let Some(&cached) = self.tc_cache.whnf_cache.get(&e) {
                            ret = Some(TcRet::Expr(cached));
                        } else {
                            stack.push(TcFrame::ContWhnfAfterNoUnfold { orig: e });
                            stack.push(TcFrame::CallWhnfNoUnfold { e, cheap_proj: false });
                        }
                    }

                    TcFrame::CallTryReduceNat(e) => {
                        if !self.ctx.export_file.config.nat_extension {
                            ret = Some(TcRet::OptExpr(None));
                        } else {
                            let (f, args) = self.ctx.unfold_apps(e);
                            match (self.ctx.read_expr(f), args.as_slice()) {
                                (Const { name, .. }, &[arg])
                                    if Some(name) == self.ctx.export_file.name_cache.nat_succ =>
                                {
                                    stack.push(TcFrame::ContNatSuccAfterWhnf);
                                    stack.push(TcFrame::CallWhnf(arg));
                                }
                                (Const { name, .. }, &[arg1, arg2]) => {
                                    if let Some(op) = self.nat_bin_op_of(name) {
                                        stack.push(TcFrame::ContNatBinAfterLhs { y: arg2, op });
                                        stack.push(TcFrame::CallWhnf(arg1));
                                    } else {
                                        ret = Some(TcRet::OptExpr(None));
                                    }
                                }
                                _ => ret = Some(TcRet::OptExpr(None)),
                            }
                        }
                    }

                    TcFrame::CallReduceProjCore { ty_name, idx, structure } => {
                        if let StringLit { ptr, .. } = self.ctx.read_expr(structure) {
                            if let Some(s) = self.ctx.str_lit_to_constructor(ptr) {
                                stack.push(TcFrame::ContReduceProjCoreAfterStr { ty_name, idx });
                                stack.push(TcFrame::CallWhnf(s));
                                continue;
                            }
                        }
                        ret = Some(TcRet::OptExpr(self.reduce_proj_core_sync(ty_name, idx, structure)));
                    }

                    TcFrame::CallWhnfNoUnfold { e, cheap_proj } => {
                        self.start_whnf_no_unfold(&mut stack, &mut ret, e, cheap_proj);
                    }

                    TcFrame::CallInfer(e, flag) => {
                        self.start_infer(&mut stack, &mut ret, e, flag);
                    }

                    TcFrame::CallDefEqBinder(x, y) => {
                        let state = self.alloc_binder_state(x, y);
                        self.drive_def_eq_binder(&mut stack, state);
                    }

                    TcFrame::CallLazyDeltaStep(x, y) => {
                        self.enter_lazy_delta_iter(&mut stack, &mut ret, x, y);
                    }

                    TcFrame::CallDefEq(x, y) => {
                        if let Some(easy) = self.def_eq_quick_check_sync(x, y) {
                            ret = Some(TcRet::Bool(easy));
                        } else if self.is_binder_pair(x, y) {
                            stack.push(TcFrame::CallDefEqBinder(x, y));
                        } else {
                            let eager = self.ctx.eager_mode;
                            let fail_key = pack_expr_pair(x, y);
                            let failed = if eager {
                                self.tc_cache.defeq_fail_eager_cache.contains(&fail_key)
                            } else {
                                self.tc_cache.defeq_fail_cache.contains(&fail_key)
                            };
                            if failed {
                                ret = Some(TcRet::Bool(false));
                            } else {
                                stack.push(TcFrame::ContDefEqCheapWhnfX { orig_x: x, orig_y: y, eager });
                                stack.push(TcFrame::CallWhnfNoUnfold { e: x, cheap_proj: true });
                            }
                        }
                    }

                    // Continuation frames should never be popped while `ret` is `None`
                    _ => unreachable!(),
                }
            }
        }

        stack.clear();
        self.eval_stack = stack;
        ret.expect("TypeChecker::eval finished without return value")
    }

    // -------------------------------------------------------------------------
    // Sub-machine drivers for `WhnfNoUnfold` & `WhnfRec`
    // -------------------------------------------------------------------------

    fn start_whnf_no_unfold(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        mut e: ExprPtr<'t>,
        cheap_proj: bool,
    ) {
        loop {
            if let Some(&cached) = self.tc_cache.whnf_no_unfolding_cache.get(&e) {
                *ret = Some(TcRet::Expr(cached));
                return;
            }
            let (e_fun, args) = self.ctx.unfold_apps(e);
            match self.ctx.read_expr(e_fun) {
                Proj { ty_name, idx, structure, .. } => {
                    let idx = idx as usize;
                    stack.push(TcFrame::ContWhnfProjAfterStruct { orig_e: e, e_fun, ty_name, idx, cheap_proj });
                    if cheap_proj {
                        stack.push(TcFrame::CallWhnfNoUnfold { e: structure, cheap_proj: true });
                    } else {
                        stack.push(TcFrame::CallWhnf(structure));
                    }
                    return;
                }
                Sort { level, .. } => {
                    debug_assert!(args.is_empty());
                    let level = self.ctx.simplify(level);
                    *ret = Some(TcRet::Expr(self.ctx.mk_sort(level)));
                    return;
                }
                Lambda { .. } if !args.is_empty() => {
                    let (mut cursor, mut n_args) = (e_fun, 0usize);
                    while let (Lambda { body, .. }, [_arg, _rest @ ..]) =
                        (self.ctx.read_expr(cursor), &args[n_args..])
                    {
                        n_args += 1;
                        cursor = body;
                    }
                    cursor = self.ctx.inst(cursor, &args[..n_args]);
                    let next = self.ctx.foldl_apps(cursor, args.into_iter().skip(n_args));
                    push_whnf_trail(stack, e, cheap_proj);
                    e = next;
                }
                Lambda { .. } => {
                    debug_assert!(args.is_empty());
                    *ret = Some(TcRet::Expr(e));
                    return;
                }
                Let { val, body, .. } => {
                    let instd = self.ctx.inst(body, &[val]);
                    let next = self.ctx.foldl_apps(instd, args.into_iter());
                    push_whnf_trail(stack, e, cheap_proj);
                    e = next;
                }
                // Lean's `whnf_fvar`: a let-local reduces to its value.
                LetLocal { val, .. } => {
                    let next = self.ctx.foldl_apps(val, args.into_iter());
                    push_whnf_trail(stack, e, cheap_proj);
                    e = next;
                }
                Const { name, levels, .. } => {
                    if matches!(self.env.get_declar(&name), Some(Declar::Quot { .. })) {
                        let q_target = if Some(name) == self.ctx.export_file.name_cache.quot_lift {
                            args.get(5).copied().map(|qmk| (qmk, 6usize))
                        } else if Some(name) == self.ctx.export_file.name_cache.quot_ind {
                            args.get(4).copied().map(|qmk| (qmk, 5usize))
                        } else {
                            None
                        };
                        if let Some((qmk_raw, rest_idx)) = q_target {
                            stack.push(TcFrame::ContWhnfQuotAfterWhnf { orig_e: e, rest_idx, cheap_proj });
                            stack.push(TcFrame::CallWhnf(qmk_raw));
                        } else {
                            *ret = Some(TcRet::Expr(e));
                        }
                        return;
                    }
                    if let Some(rec) = self.env.get_recursor(&name) {
                        if let Some(&major0) = args.get(rec.major_idx()) {
                            let is_k = rec.is_k;
                            if is_k {
                                let state = WhnfRecState {
                                    orig_e: e,
                                    const_name: name,
                                    const_levels: levels,
                                    cheap_proj,
                                    major: major0,
                                    phase: WhnfRecPhase::KInferMajorTy,
                                };
                                stack.push(TcFrame::ContWhnfRec(state));
                                stack.push(TcFrame::CallInferThenWhnf(major0, InferOnly));
                            } else {
                                let state = WhnfRecState {
                                    orig_e: e,
                                    const_name: name,
                                    const_levels: levels,
                                    cheap_proj,
                                    major: major0,
                                    phase: WhnfRecPhase::WhnfMajor,
                                };
                                stack.push(TcFrame::ContWhnfRec(state));
                                stack.push(TcFrame::CallWhnf(major0));
                            }
                            return;
                        }
                    }
                    *ret = Some(TcRet::Expr(e));
                    return;
                }
                Var { .. } => panic!("Loose bvars are not allowed"),
                Pi { .. } => {
                    debug_assert!(args.is_empty());
                    *ret = Some(TcRet::Expr(e_fun));
                    return;
                }
                App { .. } => panic!(),
                Local { .. } | NatLit { .. } | StringLit { .. } => {
                    *ret = Some(TcRet::Expr(e));
                    return;
                }
            }
        }
    }

    fn finish_whnf_rec(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        state: WhnfRecState<'t>,
    ) {
        let (major_ctor, major_ctor_args) = self.ctx.unfold_apps(state.major);
        let rec = self.env.get_recursor(&state.const_name).unwrap();
        let Some(rec_rule) = self.get_rec_rule(&rec.rec_rules, major_ctor) else {
            *ret = Some(TcRet::Expr(state.orig_e));
            return;
        };
        let info_uparams = rec.info.uparams;
        let prefix_take = (rec.num_params + rec.num_motives + rec.num_minors) as usize;
        let major_idx = rec.major_idx();

        let num_extra_params_to_major = major_ctor_args
            .len()
            .checked_sub(rec_rule.ctor_telescope_size_wo_params as usize)
            .unwrap();
        let (_, args) = self.ctx.unfold_apps(state.orig_e);
        let r = self.ctx.subst_expr_levels(rec_rule.val, info_uparams, state.const_levels);
        let r = self.ctx.foldl_apps(r, args.iter().copied().take(prefix_take));
        let r = self.ctx.foldl_apps(r, major_ctor_args.into_iter().skip(num_extra_params_to_major));
        let reduced = self.ctx.foldl_apps(r, args.into_iter().skip(major_idx + 1));

        push_whnf_trail(stack, state.orig_e, state.cheap_proj);
        stack.push(TcFrame::CallWhnfNoUnfold { e: reduced, cheap_proj: state.cheap_proj });
    }

    fn step_whnf_rec(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        mut state: WhnfRecState<'t>,
        val: TcRet<'t>,
    ) {
        match state.phase {
            WhnfRecPhase::KInferMajorTy => {
                let TcRet::Expr(major_ty) = val else { unreachable!() };
                let f = self.ctx.unfold_apps_fun(major_ty);
                let rec = self.env.get_recursor(&state.const_name).unwrap();
                let num_params = rec.num_params as usize;
                let major_ind = self.ctx.get_major_induct(rec);
                if let (Const { name, .. }, Some(n)) = (self.ctx.read_expr(f), major_ind) {
                    if name == n {
                        if let Some(new_ctor_app) = self.mk_nullary_ctor(major_ty, num_params) {
                            state.phase = WhnfRecPhase::KInferNewCtor { major_ty, new_ctor_app };
                            stack.push(TcFrame::ContWhnfRec(state));
                            stack.push(TcFrame::CallInfer(new_ctor_app, InferOnly));
                            return;
                        }
                    }
                }
                let m = state.major;
                state.phase = WhnfRecPhase::WhnfMajor;
                stack.push(TcFrame::ContWhnfRec(state));
                stack.push(TcFrame::CallWhnf(m));
            }
            WhnfRecPhase::KInferNewCtor { major_ty, new_ctor_app } => {
                let TcRet::Expr(new_type) = val else { unreachable!() };
                state.phase = WhnfRecPhase::KDefEq { new_ctor_app };
                stack.push(TcFrame::ContWhnfRec(state));
                stack.push(TcFrame::CallDefEq(major_ty, new_type));
            }
            WhnfRecPhase::KDefEq { new_ctor_app } => {
                let TcRet::Bool(eq) = val else { unreachable!() };
                if eq {
                    state.major = new_ctor_app;
                }
                let m = state.major;
                state.phase = WhnfRecPhase::WhnfMajor;
                stack.push(TcFrame::ContWhnfRec(state));
                stack.push(TcFrame::CallWhnf(m));
            }
            WhnfRecPhase::WhnfMajor => {
                let TcRet::Expr(major_whnf) = val else { unreachable!() };
                state.major = major_whnf;
                match self.ctx.read_expr(major_whnf) {
                    NatLit { ptr, .. } => {
                        state.major = self.ctx.nat_lit_to_constructor(ptr).unwrap_or(major_whnf);
                        self.finish_whnf_rec(stack, ret, state);
                    }
                    StringLit { ptr, .. } => {
                        if let Some(s) = self.ctx.str_lit_to_constructor(ptr) {
                            state.phase = WhnfRecPhase::StrLitWhnf;
                            stack.push(TcFrame::ContWhnfRec(state));
                            stack.push(TcFrame::CallWhnf(s));
                        } else {
                            self.finish_whnf_rec(stack, ret, state);
                        }
                    }
                    _ => {
                        let rec = self.env.get_recursor(&state.const_name).unwrap();
                        let ind_name = self.ctx.get_major_induct(rec).unwrap();
                        if (!self.env.can_be_struct(&ind_name)) || self.is_ctor_app(major_whnf).is_some() {
                            self.finish_whnf_rec(stack, ret, state);
                        } else {
                            state.phase = WhnfRecPhase::EtaInferType { ind_name };
                            stack.push(TcFrame::ContWhnfRec(state));
                            stack.push(TcFrame::CallInferThenWhnf(major_whnf, InferOnly));
                        }
                    }
                }
            }
            WhnfRecPhase::StrLitWhnf => {
                let TcRet::Expr(s_whnf) = val else { unreachable!() };
                state.major = s_whnf;
                self.finish_whnf_rec(stack, ret, state);
            }
            WhnfRecPhase::EtaInferType { ind_name } => {
                let TcRet::Expr(e_type) = val else { unreachable!() };
                let e_type_f = self.ctx.unfold_apps_fun(e_type);
                match self.ctx.read_expr(e_type_f) {
                    Const { name, .. } if name == ind_name => {
                        state.phase = WhnfRecPhase::EtaMayBeProp { e_type };
                        stack.push(TcFrame::ContWhnfRec(state));
                        stack.push(TcFrame::CallInferSortOf(e_type, InferOnly, "expected a sort"));
                    }
                    _ => self.finish_whnf_rec(stack, ret, state),
                }
            }
            WhnfRecPhase::EtaMayBeProp { e_type } => {
                let TcRet::Level(level) = val else { unreachable!() };
                if !self.ctx.may_be_prop(level) {
                    state.major = self.expand_eta_struct_aux(e_type, state.major).unwrap_or(state.major);
                }
                self.finish_whnf_rec(stack, ret, state);
            }
        }
    }

    // -------------------------------------------------------------------------
    // Sub-machine drivers for `Infer`
    // -------------------------------------------------------------------------

    fn start_infer(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        e: ExprPtr<'t>,
        flag: InferFlag,
    ) {
        if let Some(&cached) = self.tc_cache.infer_cache_check.get(&e) {
            *ret = Some(TcRet::Expr(cached));
            return;
        }
        if flag == InferOnly {
            if let Some(&cached) = self.tc_cache.infer_cache_no_check.get(&e) {
                *ret = Some(TcRet::Expr(cached));
                return;
            }
        }
        match self.ctx.read_expr(e) {
            Local { binder_type, .. } => {
                self.store_infer_cache(e, flag, binder_type);
                *ret = Some(TcRet::Expr(binder_type));
            }
            Var { .. } => panic!("no loose bvars allowed in infer"),
            Sort { level, .. } => {
                let r = self.infer_sort(level, flag);
                self.store_infer_cache(e, flag, r);
                *ret = Some(TcRet::Expr(r));
            }
            Const { name, levels, .. } => {
                let r = self.infer_const(name, levels, flag);
                self.store_infer_cache(e, flag, r);
                *ret = Some(TcRet::Expr(r));
            }
            NatLit { .. } => {
                assert!(self.ctx.export_file.config.nat_extension);
                let r = self.ctx.nat_type().unwrap();
                self.store_infer_cache(e, flag, r);
                *ret = Some(TcRet::Expr(r));
            }
            StringLit { .. } => {
                assert!(self.ctx.export_file.config.string_extension);
                let r = self.ctx.string_type().unwrap();
                self.store_infer_cache(e, flag, r);
                *ret = Some(TcRet::Expr(r));
            }
            App { .. } => {
                stack.push(TcFrame::ContInferCache { e, flag });
                let (fun, args) = self.ctx.unfold_apps_stack_args(e);
                let state = self.alloc_app_state(fun, args, flag);
                stack.push(TcFrame::ContInferApp(state));
                stack.push(TcFrame::CallInfer(fun, flag));
            }
            Lambda { .. } => {
                stack.push(TcFrame::ContInferCache { e, flag });
                let start_pos = self.ctx.dbj_level_counter;
                let state = self.alloc_lam_state(e, start_pos, flag);
                self.drive_infer_lambda(stack, state);
            }
            Pi { .. } => {
                stack.push(TcFrame::ContInferCache { e, flag });
                let c0 = self.ctx.dbj_level_counter;
                let state = self.alloc_pi_state(e, c0, flag);
                self.drive_infer_pi(stack, state);
            }
            Let { binder_name, binder_type, val, body, .. } => {
                stack.push(TcFrame::ContInferCache { e, flag });
                if flag == Check {
                    stack.push(TcFrame::ContInferLetAfterSort { binder_name, binder_type, val, body, flag });
                    stack.push(TcFrame::CallInferSortOf(
                        binder_type,
                        flag,
                        "infer_sort_of could not infer a sort",
                    ));
                } else {
                    self.open_let(stack, binder_name, binder_type, val, body, flag);
                }
            }
            LetLocal { binder_type, .. } => {
                self.store_infer_cache(e, flag, binder_type);
                *ret = Some(TcRet::Expr(binder_type));
            }
            Proj { ty_name, idx, structure, .. } => {
                let idx = idx as usize;
                stack.push(TcFrame::ContInferCache { e, flag });
                let dummy = structure;
                let state = Box::new(InferProjState {
                    ty_name,
                    idx,
                    structure,
                    structure_ty: dummy,
                    structure_ty_may_be_prop: false,
                    inductive_name: ty_name,
                    num_params: 0,
                    struct_ty_args: AppArgs::new(),
                    ctor_ty: dummy,
                    cursor_idx: 0,
                    phase: InferProjPhase::AfterStructTy,
                });
                stack.push(TcFrame::ContInferProj(state));
                stack.push(TcFrame::CallInferThenWhnf(structure, flag));
            }
        }
    }

    fn step_infer_app(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        mut state: Box<InferAppState<'t>>,
    ) {
        while !state.args.is_empty() {
            match self.ctx.read_expr(state.fun) {
                Pi { binder_type, body, .. } => {
                    let arg = state.args.pop().unwrap();
                    if state.flag == Check {
                        let flag = state.flag;
                        state.phase = InferAppPhase::InferArg { arg, binder_type, next_body: body };
                        stack.push(TcFrame::ContInferApp(state));
                        stack.push(TcFrame::CallInfer(arg, flag));
                        return;
                    }
                    state.ctx.push(arg);
                    state.fun = body;
                }
                _ => {
                    let as_pi = self.ctx.inst(state.fun, state.ctx.as_slice());
                    if matches!(self.ctx.read_expr(as_pi), Pi { .. }) {
                        state.ctx.clear();
                        state.fun = as_pi;
                    } else {
                        state.phase = InferAppPhase::EnsurePi;
                        stack.push(TcFrame::ContInferApp(state));
                        stack.push(TcFrame::CallWhnf(as_pi));
                        return;
                    }
                }
            }
        }
        *ret = Some(TcRet::Expr(self.ctx.inst(state.fun, state.ctx.as_slice())));
        state.args.clear();
        state.ctx.clear();
        self.free_app.push(state);
    }

    fn resume_infer_app(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        mut state: Box<InferAppState<'t>>,
        val: TcRet<'t>,
    ) {
        match state.phase {
            InferAppPhase::InferFun => {
                let TcRet::Expr(fun_ty) = val else { unreachable!() };
                state.fun = fun_ty;
                self.step_infer_app(stack, ret, state);
            }
            InferAppPhase::InferArg { arg, binder_type, next_body } => {
                let TcRet::Expr(arg_type) = val else { unreachable!() };
                let bt = self.ctx.inst(binder_type, state.ctx.as_slice());
                let saved_eager = self.ctx.eager_mode;
                if self.ctx.is_eager_reduce_app(arg) {
                    self.ctx.eager_mode = true;
                }
                state.phase = InferAppPhase::AssertDefEq { arg, next_body, saved_eager };
                stack.push(TcFrame::ContInferApp(state));
                stack.push(TcFrame::CallDefEq(bt, arg_type));
            }
            InferAppPhase::AssertDefEq { arg, next_body, saved_eager } => {
                let TcRet::Bool(ok) = val else { unreachable!() };
                assert!(ok);
                self.ctx.eager_mode = saved_eager;
                state.ctx.push(arg);
                state.fun = next_body;
                self.step_infer_app(stack, ret, state);
            }
            InferAppPhase::EnsurePi => {
                let TcRet::Expr(whnfd) = val else { unreachable!() };
                match self.ctx.read_expr(whnfd) {
                    Pi { .. } => {
                        state.ctx.clear();
                        state.fun = whnfd;
                        self.step_infer_app(stack, ret, state);
                    }
                    _ => panic!("ensure_pi could not produce a pi"),
                }
            }
        }
    }

    /// Infer the type of a `let` body under a let-local for its variable, as Lean's `infer_let`
    /// does, instead of substituting the value: the value would be copied to every use and the
    /// uses' types would take the value's shape rather than the declared type. The variable
    /// unfolds to the value in `whnf_core` (zeta), so nothing is lost.
    fn open_let(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        binder_name: NamePtr<'t>,
        binder_type: ExprPtr<'t>,
        val: ExprPtr<'t>,
        body: ExprPtr<'t>,
        flag: InferFlag,
    ) {
        let start_pos = self.ctx.dbj_level_counter;
        let local = self.ctx.mk_dbj_let_level(binder_name, binder_type, val);
        let instd = self.ctx.inst(body, &[local]);
        stack.push(TcFrame::ContInferLetFinish { local, start_pos });
        stack.push(TcFrame::CallInfer(instd, flag));
    }

    fn drive_infer_lambda(&mut self, stack: &mut Vec<TcFrame<'t>>, mut state: Box<InferLambdaState<'t>>) {
        while let Lambda { binder_name, binder_style, binder_type, body, .. } = self.ctx.read_expr(state.cursor) {
            let bt = self.ctx.inst(binder_type, state.locals.as_slice());
            state.cursor = body;
            if state.flag == Check {
                let flag = state.flag;
                state.pending_binder = Some((binder_name, binder_style, bt));
                stack.push(TcFrame::ContInferLambda(state));
                stack.push(TcFrame::CallInferSortOf(bt, flag, "infer_sort_of could not infer a sort"));
                return;
            }
            let local = self.ctx.mk_dbj_level(binder_name, binder_style, bt);
            state.locals.push(local);
        }
        let instd = self.ctx.inst(state.cursor, state.locals.as_slice());
        let flag = state.flag;
        stack.push(TcFrame::ContInferLambdaFinish(state));
        stack.push(TcFrame::CallInfer(instd, flag));
    }

    fn drive_infer_pi(&mut self, stack: &mut Vec<TcFrame<'t>>, mut state: Box<InferPiState<'t>>) {
        if let Pi { binder_name, binder_style, binder_type, body, .. } = self.ctx.read_expr(state.cursor) {
            let bt = self.ctx.inst(binder_type, state.locals.as_slice());
            let flag = state.flag;
            state.cursor = body;
            state.pending_binder = Some((binder_name, binder_style, bt));
            stack.push(TcFrame::ContInferPi(state));
            stack.push(TcFrame::CallInferSortOf(bt, flag, "infer_sort_of could not infer a sort"));
        } else {
            let instd = self.ctx.inst(state.cursor, state.locals.as_slice());
            let flag = state.flag;
            stack.push(TcFrame::ContInferPiFinish(state));
            stack.push(TcFrame::CallInferSortOf(instd, flag, "infer_sort_of could not infer a sort"));
        }
    }

    fn advance_infer_proj(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        mut state: Box<InferProjState<'t>>,
    ) {
        if state.cursor_idx < state.num_params {
            let ctor_ty = state.ctor_ty;
            state.phase = InferProjPhase::ParamWhnf;
            stack.push(TcFrame::ContInferProj(state));
            stack.push(TcFrame::CallWhnf(ctor_ty));
        } else if state.cursor_idx - state.num_params < state.idx {
            let ctor_ty = state.ctor_ty;
            state.phase = InferProjPhase::FieldWhnf;
            stack.push(TcFrame::ContInferProj(state));
            stack.push(TcFrame::CallWhnf(ctor_ty));
        } else {
            let ctor_ty = state.ctor_ty;
            state.phase = InferProjPhase::TargetWhnf;
            stack.push(TcFrame::ContInferProj(state));
            stack.push(TcFrame::CallWhnf(ctor_ty));
        }
    }

    fn resume_infer_proj(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        mut state: Box<InferProjState<'t>>,
        val: TcRet<'t>,
    ) {
        match state.phase {
            InferProjPhase::AfterStructTy => {
                let TcRet::Expr(structure_ty) = val else { unreachable!() };
                state.structure_ty = structure_ty;
                state.phase = InferProjPhase::AfterStructMayBeProp;
                stack.push(TcFrame::ContInferProj(state));
                stack.push(TcFrame::CallInferSortOf(structure_ty, InferOnly, "expected a sort"));
            }
            InferProjPhase::AfterStructMayBeProp => {
                let TcRet::Level(lvl) = val else { unreachable!() };
                state.structure_ty_may_be_prop = self.ctx.may_be_prop(lvl);
                let (_, struct_ty_name, struct_ty_levels, struct_ty_args) =
                    self.ctx.unfold_const_apps(state.structure_ty).unwrap();
                let InductiveData { info: inductive_info, all_ctor_names, num_params, .. } =
                    self.env.get_structure(&struct_ty_name, true).unwrap();
                if inductive_info.name != state.ty_name {
                    panic!(
                        "Invalid projection: {:?} != {:?}",
                        self.ctx.debug_print(inductive_info.name),
                        self.ctx.debug_print(state.ty_name)
                    );
                }
                let ConstructorData { info: ctor_info, .. } = self.env.get_constructor(&all_ctor_names[0]).unwrap();
                state.inductive_name = inductive_info.name;
                state.num_params = *num_params as usize;
                state.struct_ty_args = struct_ty_args;
                state.ctor_ty = self.ctx.subst_declar_info_levels(*ctor_info, struct_ty_levels);
                state.cursor_idx = 0;
                self.advance_infer_proj(stack, state);
            }
            InferProjPhase::ParamWhnf => {
                let TcRet::Expr(ctor_ty) = val else { unreachable!() };
                match self.ctx.read_expr(ctor_ty) {
                    Pi { body, .. } => {
                        let i = state.cursor_idx;
                        state.ctor_ty = self.ctx.inst(body, &[state.struct_ty_args[i]]);
                        state.cursor_idx += 1;
                        self.advance_infer_proj(stack, state);
                    }
                    _ => panic!("Ran out of param telescope"),
                }
            }
            InferProjPhase::FieldWhnf => {
                let TcRet::Expr(ctor_ty) = val else { unreachable!() };
                match self.ctx.read_expr(ctor_ty) {
                    Pi { binder_type, body, .. } => {
                        if self.ctx.num_loose_bvars(body) != 0 {
                            if state.structure_ty_may_be_prop {
                                state.phase = InferProjPhase::FieldPropCheck { body };
                                stack.push(TcFrame::ContInferProj(state));
                                stack.push(TcFrame::CallInferSortOf(binder_type, InferOnly, "expected a sort"));
                                return;
                            }
                            let field_i = state.cursor_idx - state.num_params;
                            let arg = self.ctx.mk_proj(state.inductive_name, field_i, state.structure);
                            state.ctor_ty = self.ctx.inst(body, &[arg]);
                        } else {
                            state.ctor_ty = body;
                        }
                        state.cursor_idx += 1;
                        self.advance_infer_proj(stack, state);
                    }
                    _ => panic!("Ran out of constructor telescope"),
                }
            }
            InferProjPhase::FieldPropCheck { body } => {
                let TcRet::Level(lvl) = val else { unreachable!() };
                if !self.ctx.is_zero(lvl) {
                    panic!("infer_proj prop");
                }
                let field_i = state.cursor_idx - state.num_params;
                let arg = self.ctx.mk_proj(state.inductive_name, field_i, state.structure);
                state.ctor_ty = self.ctx.inst(body, &[arg]);
                state.cursor_idx += 1;
                self.advance_infer_proj(stack, state);
            }
            InferProjPhase::TargetWhnf => {
                let TcRet::Expr(reduced) = val else { unreachable!() };
                match self.ctx.read_expr(reduced) {
                    Pi { binder_type, .. } => {
                        if state.structure_ty_may_be_prop {
                            state.phase = InferProjPhase::TargetPropCheck { binder_type };
                            stack.push(TcFrame::ContInferProj(state));
                            stack.push(TcFrame::CallInferSortOf(binder_type, InferOnly, "expected a sort"));
                        } else {
                            *ret = Some(TcRet::Expr(binder_type));
                        }
                    }
                    _ => panic!("Ran out of constructor telescope getting field"),
                }
            }
            InferProjPhase::TargetPropCheck { binder_type } => {
                let TcRet::Level(lvl) = val else { unreachable!() };
                if !self.ctx.is_zero(lvl) {
                    panic!("infer_proj prop");
                }
                *ret = Some(TcRet::Expr(binder_type));
            }
        }
    }

    // -------------------------------------------------------------------------
    // Sub-machine drivers for `DefEqBinder`, `LazyDeltaStep`, and `DefEq`
    // -------------------------------------------------------------------------

    #[allow(unused_parens)]
    fn drive_def_eq_binder(&mut self, stack: &mut Vec<TcFrame<'t>>, mut state: Box<DefEqBinderState<'t>>) {
        if let (
            Pi { binder_name, binder_style, binder_type: t1, body: body1, .. },
            Pi { binder_type: t2, body: body2, .. },
        )
        | (
            Lambda { binder_name, binder_style, binder_type: t1, body: body1, .. },
            Lambda { binder_type: t2, body: body2, .. },
        ) = self.ctx.read_expr_pair(state.x, state.y)
        {
            let t1 = self.ctx.inst(t1, state.locals.as_slice());
            let t2 = self.ctx.inst(t2, state.locals.as_slice());
            state.x = body1;
            state.y = body2;
            state.pending_local = Some((binder_name, binder_style, t1));
            stack.push(TcFrame::ContDefEqBinder(state));
            stack.push(TcFrame::CallDefEq(t1, t2));
        } else {
            let x = self.ctx.inst(state.x, state.locals.as_slice());
            let y = self.ctx.inst(state.y, state.locals.as_slice());
            let num_locals = u16::try_from(state.locals.len()).unwrap();
            state.locals.clear();
            self.free_binder.push(state);
            stack.push(TcFrame::ContDefEqBinderCleanup { num_locals });
            stack.push(TcFrame::CallDefEq(x, y));
        }
    }

    fn enter_lazy_delta_iter(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        x: ExprPtr<'t>,
        y: ExprPtr<'t>,
    ) {
        // 1. `def_eq_nat(x, y)`
        if self.ctx.is_nat_zero(x) && self.ctx.is_nat_zero(y) {
            *ret = Some(TcRet::Delta(FoundEqResult(true)));
            return;
        }
        if let (NatLit { .. }, NatLit { .. }) = (self.ctx.read_expr(x), self.ctx.read_expr(y)) {
            assert!(self.ctx.export_file.config.nat_extension);
            *ret = Some(TcRet::Delta(FoundEqResult(x == y)));
            return;
        }
        if let (Some(x_pred), Some(y_pred)) = (self.ctx.pred_of_nat_succ(x), self.ctx.pred_of_nat_succ(y)) {
            stack.push(TcFrame::ContBoolToDelta);
            stack.push(TcFrame::CallDefEq(x_pred, y_pred));
            return;
        }

        // 2. Remainder of `delta_try_nat(x, y)`
        if (!self.ctx.has_fvars(x) && !self.ctx.has_fvars(y)) || self.ctx.eager_mode {
            if self.can_try_reduce_nat(x) {
                let s = self.alloc_lazy_delta_state(x, y, LazyDeltaPhase::TryNatX);
                stack.push(TcFrame::ContLazyDelta(s));
                stack.push(TcFrame::CallTryReduceNat(x));
                return;
            }
            if self.can_try_reduce_nat(y) {
                let s = self.alloc_lazy_delta_state(x, y, LazyDeltaPhase::TryNatY);
                stack.push(TcFrame::ContLazyDelta(s));
                stack.push(TcFrame::CallTryReduceNat(y));
                return;
            }
        }

        self.step_lazy_delta_defs(stack, ret, x, y);
    }

    fn step_lazy_delta_defs(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        x: ExprPtr<'t>,
        y: ExprPtr<'t>,
    ) {
        let (r1, r2) = (self.get_applied_def(x), self.get_applied_def(y));
        match (r1, r2) {
            (None, None) => {
                *ret = Some(TcRet::Delta(Exhausted(x, y)));
            }
            (Some(..), None) => {
                if matches!(self.ctx.read_expr(self.ctx.unfold_apps_fun(y)), Proj { .. }) {
                    let s = self.alloc_lazy_delta_state(x, y, LazyDeltaPhase::UnfoldProjY);
                    stack.push(TcFrame::ContLazyDelta(s));
                    stack.push(TcFrame::CallWhnfNoUnfold { e: y, cheap_proj: false });
                } else {
                    let ux = self.unfold_def(x).unwrap();
                    let s = self.alloc_lazy_delta_state(x, y, LazyDeltaPhase::DeltaXOnly);
                    stack.push(TcFrame::ContLazyDelta(s));
                    stack.push(TcFrame::CallWhnfNoUnfold { e: ux, cheap_proj: true });
                }
            }
            (None, Some(..)) => {
                if matches!(self.ctx.read_expr(self.ctx.unfold_apps_fun(x)), Proj { .. }) {
                    let s = self.alloc_lazy_delta_state(x, y, LazyDeltaPhase::UnfoldProjX);
                    stack.push(TcFrame::ContLazyDelta(s));
                    stack.push(TcFrame::CallWhnfNoUnfold { e: x, cheap_proj: false });
                } else {
                    let uy = self.unfold_def(y).unwrap();
                    let s = self.alloc_lazy_delta_state(x, y, LazyDeltaPhase::DeltaYOnly);
                    stack.push(TcFrame::ContLazyDelta(s));
                    stack.push(TcFrame::CallWhnfNoUnfold { e: uy, cheap_proj: true });
                }
            }
            (Some((_, l_hint)), Some((_, r_hint))) if l_hint.is_lt(&r_hint) => {
                let uy = self.unfold_def(y).unwrap();
                let s = self.alloc_lazy_delta_state(x, y, LazyDeltaPhase::DeltaYOnly);
                stack.push(TcFrame::ContLazyDelta(s));
                stack.push(TcFrame::CallWhnfNoUnfold { e: uy, cheap_proj: true });
            }
            (Some((_, l_hint)), Some((_, r_hint))) if r_hint.is_lt(&l_hint) => {
                let ux = self.unfold_def(x).unwrap();
                let s = self.alloc_lazy_delta_state(x, y, LazyDeltaPhase::DeltaXOnly);
                stack.push(TcFrame::ContLazyDelta(s));
                stack.push(TcFrame::CallWhnfNoUnfold { e: ux, cheap_proj: true });
            }
            (Some((x_name, l_hint)), Some((y_name, r_hint))) => {
                if x_name == y_name
                    && matches!((l_hint, r_hint), (ReducibilityHint::Regular(..), ReducibilityHint::Regular(..)))
                    && l_hint == r_hint
                    && !self.failure_cache_contains(x, y)
                    && matches!(self.ctx.read_expr_pair(x, y), (App { .. }, App { .. }))
                {
                    let (l_fun, mut l_args) = self.ctx.unfold_apps(x);
                    let (r_fun, mut r_args) = self.ctx.unfold_apps(y);
                    match self.ctx.read_expr_pair(l_fun, r_fun) {
                        (Const { levels: l_levels, .. }, Const { levels: r_levels, .. }) => {
                            if l_args.len() == r_args.len() {
                                if let (Some(ax), Some(ay)) = (l_args.pop(), r_args.pop()) {
                                    let s = self.alloc_lazy_delta_state(
                                        x,
                                        y,
                                        LazyDeltaPhase::CongrArgs {
                                            l_levels,
                                            r_levels,
                                            l_args,
                                            r_args,
                                        },
                                    );
                                    stack.push(TcFrame::ContLazyDelta(s));
                                    stack.push(TcFrame::CallDefEq(ax, ay));
                                    return;
                                } else if self.ctx.eq_antisymm_many(l_levels, r_levels) {
                                    *ret = Some(TcRet::Delta(FoundEqResult(true)));
                                    return;
                                } else {
                                    self.failure_cache_insert(x, y);
                                }
                            } else {
                                self.failure_cache_insert(x, y);
                            }
                        }
                        _ => panic!(),
                    }
                }
                let ux = self.unfold_def(x).unwrap();
                let s = self.alloc_lazy_delta_state(x, y, LazyDeltaPhase::DeltaBothWaitX);
                stack.push(TcFrame::ContLazyDelta(s));
                stack.push(TcFrame::CallWhnfNoUnfold { e: ux, cheap_proj: true });
            }
        }
    }

    fn finish_lazy_delta_step(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        x: ExprPtr<'t>,
        y: ExprPtr<'t>,
    ) {
        if let Some(quick_result) = self.def_eq_quick_check_sync(x, y) {
            *ret = Some(TcRet::Delta(FoundEqResult(quick_result)));
        } else if self.is_binder_pair(x, y) {
            stack.push(TcFrame::ContBoolToDelta);
            stack.push(TcFrame::CallDefEqBinder(x, y));
        } else {
            self.enter_lazy_delta_iter(stack, ret, x, y);
        }
    }

    fn resume_lazy_delta(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        mut state: Box<LazyDeltaState<'t>>,
        val: TcRet<'t>,
    ) {
        match &mut state.phase {
            LazyDeltaPhase::TryNatX => {
                let TcRet::OptExpr(opt_x) = val else { unreachable!() };
                if let Some(xprime) = opt_x {
                    let sy = state.y;
                    self.free_lazy_delta.push(state);
                    stack.push(TcFrame::ContBoolToDelta);
                    stack.push(TcFrame::CallDefEq(xprime, sy));
                } else if self.can_try_reduce_nat(state.y) {
                    let y = state.y;
                    state.phase = LazyDeltaPhase::TryNatY;
                    stack.push(TcFrame::ContLazyDelta(state));
                    stack.push(TcFrame::CallTryReduceNat(y));
                } else {
                    let (sx, sy) = (state.x, state.y);
                    self.free_lazy_delta.push(state);
                    self.step_lazy_delta_defs(stack, ret, sx, sy);
                }
            }
            LazyDeltaPhase::TryNatY => {
                let TcRet::OptExpr(opt_y) = val else { unreachable!() };
                let (sx, sy) = (state.x, state.y);
                self.free_lazy_delta.push(state);
                if let Some(yprime) = opt_y {
                    stack.push(TcFrame::ContBoolToDelta);
                    stack.push(TcFrame::CallDefEq(sx, yprime));
                } else {
                    self.step_lazy_delta_defs(stack, ret, sx, sy);
                }
            }
            LazyDeltaPhase::UnfoldProjY => {
                let TcRet::Expr(yprime) = val else { unreachable!() };
                if yprime != state.y {
                    let sx = state.x;
                    self.free_lazy_delta.push(state);
                    self.finish_lazy_delta_step(stack, ret, sx, yprime);
                } else {
                    let ux = self.unfold_def(state.x).unwrap();
                    state.phase = LazyDeltaPhase::DeltaXOnly;
                    stack.push(TcFrame::ContLazyDelta(state));
                    stack.push(TcFrame::CallWhnfNoUnfold { e: ux, cheap_proj: true });
                }
            }
            LazyDeltaPhase::UnfoldProjX => {
                let TcRet::Expr(xprime) = val else { unreachable!() };
                if xprime != state.x {
                    let sy = state.y;
                    self.free_lazy_delta.push(state);
                    self.finish_lazy_delta_step(stack, ret, xprime, sy);
                } else {
                    let uy = self.unfold_def(state.y).unwrap();
                    state.phase = LazyDeltaPhase::DeltaYOnly;
                    stack.push(TcFrame::ContLazyDelta(state));
                    stack.push(TcFrame::CallWhnfNoUnfold { e: uy, cheap_proj: true });
                }
            }
            LazyDeltaPhase::DeltaXOnly => {
                let TcRet::Expr(x_d) = val else { unreachable!() };
                let sy = state.y;
                self.free_lazy_delta.push(state);
                self.finish_lazy_delta_step(stack, ret, x_d, sy);
            }
            LazyDeltaPhase::DeltaYOnly => {
                let TcRet::Expr(y_d) = val else { unreachable!() };
                let sx = state.x;
                self.free_lazy_delta.push(state);
                self.finish_lazy_delta_step(stack, ret, sx, y_d);
            }
            LazyDeltaPhase::CongrArgs { l_levels, r_levels, l_args, r_args } => {
                let TcRet::Bool(arg_eq) = val else { unreachable!() };
                if !arg_eq {
                    self.failure_cache_insert(state.x, state.y);
                    let ux = self.unfold_def(state.x).unwrap();
                    state.phase = LazyDeltaPhase::DeltaBothWaitX;
                    stack.push(TcFrame::ContLazyDelta(state));
                    stack.push(TcFrame::CallWhnfNoUnfold { e: ux, cheap_proj: true });
                } else if let (Some(ax), Some(ay)) = (l_args.pop(), r_args.pop()) {
                    stack.push(TcFrame::ContLazyDelta(state));
                    stack.push(TcFrame::CallDefEq(ax, ay));
                } else if self.ctx.eq_antisymm_many(*l_levels, *r_levels) {
                    state.phase = LazyDeltaPhase::TryNatX;
                    self.free_lazy_delta.push(state);
                    *ret = Some(TcRet::Delta(FoundEqResult(true)));
                } else {
                    self.failure_cache_insert(state.x, state.y);
                    let ux = self.unfold_def(state.x).unwrap();
                    state.phase = LazyDeltaPhase::DeltaBothWaitX;
                    stack.push(TcFrame::ContLazyDelta(state));
                    stack.push(TcFrame::CallWhnfNoUnfold { e: ux, cheap_proj: true });
                }
            }
            LazyDeltaPhase::DeltaBothWaitX => {
                let TcRet::Expr(x_d) = val else { unreachable!() };
                state.x = x_d;
                let uy = self.unfold_def(state.y).unwrap();
                state.phase = LazyDeltaPhase::DeltaBothWaitY;
                stack.push(TcFrame::ContLazyDelta(state));
                stack.push(TcFrame::CallWhnfNoUnfold { e: uy, cheap_proj: true });
            }
            LazyDeltaPhase::DeltaBothWaitY => {
                let TcRet::Expr(y_d) = val else { unreachable!() };
                let sx = state.x;
                self.free_lazy_delta.push(state);
                self.finish_lazy_delta_step(stack, ret, sx, y_d);
            }
        }
    }

    fn after_def_eq_bool_true(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        orig_x: ExprPtr<'t>,
        orig_y: ExprPtr<'t>,
        eager: bool,
        x_n: ExprPtr<'t>,
        y_n: ExprPtr<'t>,
    ) {
        if let Some(easy) = self.def_eq_quick_check_sync(x_n, y_n) {
            *ret = Some(TcRet::Bool(easy));
        } else if self.is_binder_pair(x_n, y_n) {
            stack.push(TcFrame::CallDefEqBinder(x_n, y_n));
        } else {
            stack.push(TcFrame::ContDefEqCacheFinish { x: orig_x, y: orig_y, eager });
            let body = self.alloc_defeq_body_state(x_n, y_n);
            stack.push(TcFrame::ContDefEqBody(body));
            stack.push(TcFrame::CallInfer(x_n, InferOnly));
        }
    }

    fn try_def_eq_proj_or_whnf(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        mut state: Box<DefEqBodyState<'t>>,
    ) {
        if let (
            Proj { ty_name: ty_name_l, idx: idx_l, structure: structure_l, .. },
            Proj { ty_name: ty_name_r, idx: idx_r, structure: structure_r, .. },
        ) = self.ctx.read_expr_pair(state.x_n, state.y_n)
        {
            if ty_name_l == ty_name_r && idx_l == idx_r {
                // `a.i =?= b.i` is settled by lazily delta-unfolding `a` and `b`. The structures
                // arrive un-reduced (`whnf_core` keeps a projection whose structure is not a
                // constructor application as written), so when one side is a beta/zeta redex of
                // the other the lazy loop unfolds definitions instead of noticing they agree.
                // Compare their `whnf_core` forms first: identical forms settle the projections
                // immediately; anything else continues on the original structures.
                state.phase = DefEqBodyPhase::ProjCheapWhnfL {
                    ty_name: ty_name_l,
                    idx: idx_l as usize,
                    sl: structure_l,
                    sr: structure_r,
                };
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallWhnfNoUnfold { e: structure_l, cheap_proj: true });
                return;
            }
        }
        self.start_def_eq_full_whnf(stack, state);
    }

    fn start_def_eq_full_whnf(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        mut state: Box<DefEqBodyState<'t>>,
    ) {
        let xn0 = state.x_n;
        let yn0 = state.y_n;
        state.phase = DefEqBodyPhase::FullWhnfX { xn0, yn0 };
        stack.push(TcFrame::ContDefEqBody(state));
        stack.push(TcFrame::CallWhnfNoUnfold { e: xn0, cheap_proj: false });
    }

    fn start_def_eq_fallbacks(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        mut state: Box<DefEqBodyState<'t>>,
    ) {
        let (f1, args1) = self.ctx.unfold_apps(state.x_n);
        if !args1.is_empty() {
            let (f2, args2) = self.ctx.unfold_apps(state.y_n);
            if !args2.is_empty() && args1.len() == args2.len() {
                let a0 = args1[0];
                let b0 = args2[0];
                state.phase = DefEqBodyPhase::AppArgs { f1, f2, args1, args2, idx: 1 };
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallDefEq(a0, b0));
                return;
            }
        }
        self.start_eta_expansion_1(stack, state);
    }

    fn start_eta_expansion_1(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        mut state: Box<DefEqBodyState<'t>>,
    ) {
        if matches!(self.ctx.read_expr(state.x_n), Lambda { .. }) {
            let y_n = state.y_n;
            state.phase = DefEqBodyPhase::Eta1InferYTy;
            stack.push(TcFrame::ContDefEqBody(state));
            stack.push(TcFrame::CallInferThenWhnf(y_n, InferOnly));
        } else {
            self.start_eta_expansion_2(stack, state);
        }
    }

    fn start_eta_expansion_2(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        mut state: Box<DefEqBodyState<'t>>,
    ) {
        if matches!(self.ctx.read_expr(state.y_n), Lambda { .. }) {
            let x_n = state.x_n;
            state.phase = DefEqBodyPhase::Eta2InferXTy;
            stack.push(TcFrame::ContDefEqBody(state));
            stack.push(TcFrame::CallInferThenWhnf(x_n, InferOnly));
        } else {
            self.start_eta_struct_1(stack, state);
        }
    }

    fn start_eta_struct_1(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        mut state: Box<DefEqBodyState<'t>>,
    ) {
        if let Some((ind_name, num_params, args)) = self.eta_struct_candidate(state.y_n) {
            let x_n = state.x_n;
            state.phase = DefEqBodyPhase::EtaStruct1InferX { ind_name, num_params, args };
            stack.push(TcFrame::ContDefEqBody(state));
            stack.push(TcFrame::CallInfer(x_n, InferOnly));
        } else {
            self.start_eta_struct_2(stack, state);
        }
    }

    fn start_eta_struct_2(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        mut state: Box<DefEqBodyState<'t>>,
    ) {
        if let Some((ind_name, num_params, args)) = self.eta_struct_candidate(state.x_n) {
            let y_n = state.y_n;
            state.phase = DefEqBodyPhase::EtaStruct2InferX { ind_name, num_params, args };
            stack.push(TcFrame::ContDefEqBody(state));
            stack.push(TcFrame::CallInfer(y_n, InferOnly));
        } else {
            self.start_str_lit_1(stack, state);
        }
    }

    fn start_str_lit_1(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        mut state: Box<DefEqBodyState<'t>>,
    ) {
        if let Some(ctor_e) = self.str_lit_expansion_candidate(state.x_n, state.y_n) {
            state.phase = DefEqBodyPhase::StrLit1Whnf;
            stack.push(TcFrame::ContDefEqBody(state));
            stack.push(TcFrame::CallWhnf(ctor_e));
        } else {
            self.start_str_lit_2(stack, state);
        }
    }

    fn start_str_lit_2(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        mut state: Box<DefEqBodyState<'t>>,
    ) {
        if let Some(ctor_e) = self.str_lit_expansion_candidate(state.y_n, state.x_n) {
            state.phase = DefEqBodyPhase::StrLit2Whnf;
            stack.push(TcFrame::ContDefEqBody(state));
            stack.push(TcFrame::CallWhnf(ctor_e));
        } else {
            self.start_def_eq_unit(stack, state);
        }
    }

    fn start_def_eq_unit(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        mut state: Box<DefEqBodyState<'t>>,
    ) {
        let x_n = state.x_n;
        state.phase = DefEqBodyPhase::UnitInferXTy;
        stack.push(TcFrame::ContDefEqBody(state));
        stack.push(TcFrame::CallInferThenWhnf(x_n, InferOnly));
    }

    fn resume_def_eq_body(
        &mut self,
        stack: &mut Vec<TcFrame<'t>>,
        ret: &mut Option<TcRet<'t>>,
        mut state: Box<DefEqBodyState<'t>>,
        val: TcRet<'t>,
    ) {
        let phase = std::mem::replace(&mut state.phase, DefEqBodyPhase::LazyDelta);
        match phase {
            DefEqBodyPhase::ProofIrrelInferX => {
                let TcRet::Expr(l_type) = val else { unreachable!() };
                state.phase = DefEqBodyPhase::ProofIrrelSortX { l_type };
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallInferSortOf(l_type, InferOnly, "expected a sort"));
            }
            DefEqBodyPhase::ProofIrrelSortX { l_type } => {
                let TcRet::Level(lvl) = val else { unreachable!() };
                if self.ctx.is_zero(lvl) {
                    let y_n = state.y_n;
                    state.phase = DefEqBodyPhase::ProofIrrelInferY { l_type };
                    stack.push(TcFrame::ContDefEqBody(state));
                    stack.push(TcFrame::CallInfer(y_n, InferOnly));
                } else {
                    let (x_n, y_n) = (state.x_n, state.y_n);
                    state.phase = DefEqBodyPhase::LazyDelta;
                    stack.push(TcFrame::ContDefEqBody(state));
                    stack.push(TcFrame::CallLazyDeltaStep(x_n, y_n));
                }
            }
            DefEqBodyPhase::ProofIrrelInferY { l_type } => {
                let TcRet::Expr(r_type) = val else { unreachable!() };
                self.free_defeq_body.push(state);
                stack.push(TcFrame::CallDefEq(l_type, r_type));
            }
            DefEqBodyPhase::LazyDelta => {
                let TcRet::Delta(dr) = val else { unreachable!() };
                match dr {
                    FoundEqResult(short) => {
                        self.free_defeq_body.push(state);
                        *ret = Some(TcRet::Bool(short));
                    }
                    Exhausted(x_n, y_n) => {
                        state.x_n = x_n;
                        state.y_n = y_n;
                        if self.def_eq_const(x_n, y_n) {
                            self.free_defeq_body.push(state);
                            *ret = Some(TcRet::Bool(true));
                        } else if let (
                            Local { id: x_id, binder_type: tx, .. },
                            Local { id: y_id, binder_type: ty, .. },
                        ) = self.ctx.read_expr_pair(x_n, y_n)
                        {
                            if x_id == y_id {
                                state.phase = DefEqBodyPhase::AfterLocalEq;
                                stack.push(TcFrame::ContDefEqBody(state));
                                stack.push(TcFrame::CallDefEq(tx, ty));
                            } else {
                                self.try_def_eq_proj_or_whnf(stack, state);
                            }
                        } else {
                            self.try_def_eq_proj_or_whnf(stack, state);
                        }
                    }
                }
            }
            DefEqBodyPhase::AfterLocalEq => {
                let TcRet::Bool(eq) = val else { unreachable!() };
                if eq {
                    self.free_defeq_body.push(state);
                    *ret = Some(TcRet::Bool(true));
                } else {
                    self.try_def_eq_proj_or_whnf(stack, state);
                }
            }
            DefEqBodyPhase::ProjCheapWhnfL { ty_name, idx, sl, sr } => {
                let TcRet::Expr(sl_n) = val else { unreachable!() };
                state.phase = DefEqBodyPhase::ProjCheapWhnfR { ty_name, idx, sl, sr, sl_n };
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallWhnfNoUnfold { e: sr, cheap_proj: true });
            }
            DefEqBodyPhase::ProjCheapWhnfR { ty_name, idx, sl, sr, sl_n } => {
                let TcRet::Expr(sr_n) = val else { unreachable!() };
                if self.def_eq_quick_check_sync(sl_n, sr_n) == Some(true) {
                    self.free_defeq_body.push(state);
                    *ret = Some(TcRet::Bool(true));
                } else {
                    state.phase = DefEqBodyPhase::ProjLazyDelta { ty_name, idx };
                    stack.push(TcFrame::ContDefEqBody(state));
                    stack.push(TcFrame::CallLazyDeltaStep(sl, sr));
                }
            }
            DefEqBodyPhase::ProjLazyDelta { ty_name, idx } => {
                let TcRet::Delta(dr) = val else { unreachable!() };
                match dr {
                    FoundEqResult(true) => {
                        self.free_defeq_body.push(state);
                        *ret = Some(TcRet::Bool(true));
                    }
                    FoundEqResult(false) => self.start_def_eq_full_whnf(stack, state),
                    Exhausted(sx, sy) => {
                        state.phase = DefEqBodyPhase::ProjCoreLhs { ty_name, idx, sx, sy };
                        stack.push(TcFrame::ContDefEqBody(state));
                        stack.push(TcFrame::CallReduceProjCore { ty_name, idx, structure: sx });
                    }
                }
            }
            DefEqBodyPhase::ProjCoreLhs { ty_name, idx, sx, sy } => {
                let TcRet::OptExpr(opt_xi) = val else { unreachable!() };
                state.phase = DefEqBodyPhase::ProjCoreRhs { sx, sy, opt_xi };
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallReduceProjCore { ty_name, idx, structure: sy });
            }
            DefEqBodyPhase::ProjCoreRhs { sx, sy, opt_xi } => {
                let TcRet::OptExpr(opt_yi) = val else { unreachable!() };
                let (tx, ty) = match (opt_xi, opt_yi) {
                    (Some(x_i), Some(y_i)) => (x_i, y_i),
                    _ => (sx, sy),
                };
                state.phase = DefEqBodyPhase::AfterProjEq;
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallDefEq(tx, ty));
            }
            DefEqBodyPhase::AfterProjEq => {
                let TcRet::Bool(eq) = val else { unreachable!() };
                if eq {
                    self.free_defeq_body.push(state);
                    *ret = Some(TcRet::Bool(true));
                } else {
                    self.start_def_eq_full_whnf(stack, state);
                }
            }
            DefEqBodyPhase::FullWhnfX { xn0, yn0 } => {
                let TcRet::Expr(x_n) = val else { unreachable!() };
                state.x_n = x_n;
                state.phase = DefEqBodyPhase::FullWhnfY { xn0, yn0 };
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallWhnfNoUnfold { e: yn0, cheap_proj: false });
            }
            DefEqBodyPhase::FullWhnfY { xn0, yn0 } => {
                let TcRet::Expr(y_n) = val else { unreachable!() };
                state.y_n = y_n;
                if state.x_n != xn0 || state.y_n != yn0 {
                    let (nx, ny) = (state.x_n, state.y_n);
                    self.free_defeq_body.push(state);
                    stack.push(TcFrame::CallDefEq(nx, ny));
                } else {
                    self.start_def_eq_fallbacks(stack, state);
                }
            }
            DefEqBodyPhase::AppArgs { f1, f2, args1, args2, idx } => {
                let TcRet::Bool(eq) = val else { unreachable!() };
                if !eq {
                    self.start_eta_expansion_1(stack, state);
                } else if idx < args1.len() {
                    let ax = args1[idx];
                    let ay = args2[idx];
                    state.phase = DefEqBodyPhase::AppArgs { f1, f2, args1, args2, idx: idx + 1 };
                    stack.push(TcFrame::ContDefEqBody(state));
                    stack.push(TcFrame::CallDefEq(ax, ay));
                } else {
                    state.phase = DefEqBodyPhase::AppFun;
                    stack.push(TcFrame::ContDefEqBody(state));
                    stack.push(TcFrame::CallDefEq(f1, f2));
                }
            }
            DefEqBodyPhase::AppFun => {
                let TcRet::Bool(eq) = val else { unreachable!() };
                if eq {
                    self.free_defeq_body.push(state);
                    *ret = Some(TcRet::Bool(true));
                } else {
                    self.start_eta_expansion_1(stack, state);
                }
            }
            DefEqBodyPhase::Eta1InferYTy => {
                let TcRet::Expr(y_ty) = val else { unreachable!() };
                if let Pi { binder_name, binder_type, binder_style, .. } = self.ctx.read_expr(y_ty) {
                    let v0 = self.ctx.mk_var(0);
                    let new_body = self.ctx.mk_app(state.y_n, v0);
                    let new_lambda = self.ctx.mk_lambda(binder_name, binder_style, binder_type, new_body);
                    let x_n = state.x_n;
                    state.phase = DefEqBodyPhase::Eta1DefEq;
                    stack.push(TcFrame::ContDefEqBody(state));
                    stack.push(TcFrame::CallDefEq(x_n, new_lambda));
                } else {
                    self.start_eta_expansion_2(stack, state);
                }
            }
            DefEqBodyPhase::Eta1DefEq => {
                let TcRet::Bool(eq) = val else { unreachable!() };
                if eq {
                    self.free_defeq_body.push(state);
                    *ret = Some(TcRet::Bool(true));
                } else {
                    self.start_eta_expansion_2(stack, state);
                }
            }
            DefEqBodyPhase::Eta2InferXTy => {
                let TcRet::Expr(x_ty) = val else { unreachable!() };
                if let Pi { binder_name, binder_type, binder_style, .. } = self.ctx.read_expr(x_ty) {
                    let v0 = self.ctx.mk_var(0);
                    let new_body = self.ctx.mk_app(state.x_n, v0);
                    let new_lambda = self.ctx.mk_lambda(binder_name, binder_style, binder_type, new_body);
                    let y_n = state.y_n;
                    state.phase = DefEqBodyPhase::Eta2DefEq;
                    stack.push(TcFrame::ContDefEqBody(state));
                    stack.push(TcFrame::CallDefEq(y_n, new_lambda));
                } else {
                    self.start_eta_struct_1(stack, state);
                }
            }
            DefEqBodyPhase::Eta2DefEq => {
                let TcRet::Bool(eq) = val else { unreachable!() };
                if eq {
                    self.free_defeq_body.push(state);
                    *ret = Some(TcRet::Bool(true));
                } else {
                    self.start_eta_struct_1(stack, state);
                }
            }
            DefEqBodyPhase::EtaStruct1InferX { ind_name, num_params, args } => {
                let TcRet::Expr(x_type) = val else { unreachable!() };
                let y_n = state.y_n;
                state.phase = DefEqBodyPhase::EtaStruct1InferY { ind_name, num_params, args, x_type };
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallInfer(y_n, InferOnly));
            }
            DefEqBodyPhase::EtaStruct1InferY { ind_name, num_params, args, x_type } => {
                let TcRet::Expr(y_type) = val else { unreachable!() };
                let lhs = state.x_n;
                state.phase = DefEqBodyPhase::EtaStruct1Fields {
                    lhs,
                    ind_name,
                    num_params,
                    args,
                    idx: num_params,
                };
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallDefEq(x_type, y_type));
            }
            DefEqBodyPhase::EtaStruct1Fields { lhs, ind_name, num_params, args, idx } => {
                let TcRet::Bool(eq) = val else { unreachable!() };
                if !eq {
                    self.start_eta_struct_2(stack, state);
                } else if idx < args.len() {
                    let proj = self.ctx.mk_proj(ind_name, idx - num_params, lhs);
                    let rhs = args[idx];
                    state.phase = DefEqBodyPhase::EtaStruct1Fields {
                        lhs,
                        ind_name,
                        num_params,
                        args,
                        idx: idx + 1,
                    };
                    stack.push(TcFrame::ContDefEqBody(state));
                    stack.push(TcFrame::CallDefEq(proj, rhs));
                } else {
                    self.free_defeq_body.push(state);
                    *ret = Some(TcRet::Bool(true));
                }
            }
            DefEqBodyPhase::EtaStruct2InferX { ind_name, num_params, args } => {
                let TcRet::Expr(x_type) = val else { unreachable!() };
                let x_n = state.x_n;
                state.phase = DefEqBodyPhase::EtaStruct2InferY { ind_name, num_params, args, x_type };
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallInfer(x_n, InferOnly));
            }
            DefEqBodyPhase::EtaStruct2InferY { ind_name, num_params, args, x_type } => {
                let TcRet::Expr(y_type) = val else { unreachable!() };
                let lhs = state.y_n;
                state.phase = DefEqBodyPhase::EtaStruct2Fields {
                    lhs,
                    ind_name,
                    num_params,
                    args,
                    idx: num_params,
                };
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallDefEq(x_type, y_type));
            }
            DefEqBodyPhase::EtaStruct2Fields { lhs, ind_name, num_params, args, idx } => {
                let TcRet::Bool(eq) = val else { unreachable!() };
                if !eq {
                    self.start_str_lit_1(stack, state);
                } else if idx < args.len() {
                    let proj = self.ctx.mk_proj(ind_name, idx - num_params, lhs);
                    let rhs = args[idx];
                    state.phase = DefEqBodyPhase::EtaStruct2Fields {
                        lhs,
                        ind_name,
                        num_params,
                        args,
                        idx: idx + 1,
                    };
                    stack.push(TcFrame::ContDefEqBody(state));
                    stack.push(TcFrame::CallDefEq(proj, rhs));
                } else {
                    self.free_defeq_body.push(state);
                    *ret = Some(TcRet::Bool(true));
                }
            }
            DefEqBodyPhase::StrLit1Whnf => {
                let TcRet::Expr(lhs) = val else { unreachable!() };
                let y_n = state.y_n;
                state.phase = DefEqBodyPhase::StrLit1DefEq;
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallDefEq(lhs, y_n));
            }
            DefEqBodyPhase::StrLit1DefEq => {
                let TcRet::Bool(eq) = val else { unreachable!() };
                if eq {
                    self.free_defeq_body.push(state);
                    *ret = Some(TcRet::Bool(true));
                } else {
                    self.start_str_lit_2(stack, state);
                }
            }
            DefEqBodyPhase::StrLit2Whnf => {
                let TcRet::Expr(lhs) = val else { unreachable!() };
                let x_n = state.x_n;
                state.phase = DefEqBodyPhase::StrLit2DefEq;
                stack.push(TcFrame::ContDefEqBody(state));
                stack.push(TcFrame::CallDefEq(lhs, x_n));
            }
            DefEqBodyPhase::StrLit2DefEq => {
                let TcRet::Bool(eq) = val else { unreachable!() };
                if eq {
                    self.free_defeq_body.push(state);
                    *ret = Some(TcRet::Bool(true));
                } else {
                    self.start_def_eq_unit(stack, state);
                }
            }
            DefEqBodyPhase::UnitInferXTy => {
                let TcRet::Expr(x_ty) = val else { unreachable!() };
                let is_unit = (|| {
                    let (_, name, _levels, _) = self.ctx.unfold_const_apps(x_ty)?;
                    let InductiveData { all_ctor_names, .. } = self.env.get_structure(&name, false)?;
                    let ctor = self.env.get_constructor(&all_ctor_names[0])?;
                    Some(ctor.num_fields == 0)
                })();
                if is_unit == Some(true) {
                    let y_n = state.y_n;
                    state.phase = DefEqBodyPhase::UnitInferYTy { x_ty };
                    stack.push(TcFrame::ContDefEqBody(state));
                    stack.push(TcFrame::CallInfer(y_n, InferOnly));
                } else {
                    self.free_defeq_body.push(state);
                    *ret = Some(TcRet::Bool(false));
                }
            }
            DefEqBodyPhase::UnitInferYTy { x_ty } => {
                let TcRet::Expr(y_type) = val else { unreachable!() };
                self.free_defeq_body.push(state);
                stack.push(TcFrame::CallDefEq(x_ty, y_type));
            }
        }
    }
}
