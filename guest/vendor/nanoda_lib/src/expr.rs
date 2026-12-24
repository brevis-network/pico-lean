//! Implementation of Lean expressions
use crate::util::{BigUintPtr, ExprPtr, LevelPtr, LevelsPtr, NamePtr, StringPtr, TcCtx, SortedPair, FxHashSet, new_fx_hash_set};
use num_bigint::BigUint;
use num_traits::identities::Zero;
use Expr::*;
use serde::Deserialize;

pub(crate) const VAR_HASH: u64 = 281;
pub(crate) const SORT_HASH: u64 = 563;
pub(crate) const CONST_HASH: u64 = 1129;
pub(crate) const PROJ_HASH: u64 = 17;
pub(crate) const LAMBDA_HASH: u64 = 431;
pub(crate) const LET_HASH: u64 = 241;
pub(crate) const PI_HASH: u64 = 719;
pub(crate) const APP_HASH: u64 = 233;
pub(crate) const LOCAL_HASH: u64 = 211;
pub(crate) const LET_LOCAL_HASH: u64 = 1801;
pub(crate) const STRING_LIT_HASH: u64 = 1493;
pub(crate) const NAT_LIT_HASH: u64 = 1583;

/// Packed `(has_fvars, has_univ_params, nondep)` flags on `Expr::Let` (`1 byte`), keeping every
/// `Expr` variant `<= 19 bytes` so `std::mem::size_of::<Expr>() == 20` (`align = 4`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct SubExprFlags(u8);

impl SubExprFlags {
    const HAS_FVARS: u8 = 1 << 0;
    const HAS_UNIV_PARAMS: u8 = 1 << 1;
    const NONDEP: u8 = 1 << 2;

    #[inline]
    pub const fn new(has_fvars: bool, has_univ_params: bool, nondep: bool) -> Self {
        Self((has_fvars as u8) | ((has_univ_params as u8) << 1) | ((nondep as u8) << 2))
    }
    #[inline]
    pub const fn has_fvars(self) -> bool {
        (self.0 & Self::HAS_FVARS) != 0
    }
    #[inline]
    pub const fn has_univ_params(self) -> bool {
        (self.0 & Self::HAS_UNIV_PARAMS) != 0
    }
    #[inline]
    pub const fn nondep(self) -> bool {
        (self.0 & Self::NONDEP) != 0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Expr<'a> {
    /// A string literal with a pointer to a utf-8 string.
    StringLit {
        ptr: StringPtr<'a>,
    },
    /// A nat literal, holds a pointer to an arbitrary precision bignum.
    NatLit {
        ptr: BigUintPtr<'a>,
    },
    Proj {
        /// The name of the structure being projected. E.g. `Prod` if this is
        /// projection 0 of `Prod.mk ..`
        ty_name: NamePtr<'a>,
        /// The 0-based position of the constructor argument, not considering the
        /// parameters.
        idx: u32,
        structure: ExprPtr<'a>,
        num_loose_bvars: u16,
        has_fvars: bool,
        has_univ_params: bool,
    },
    /// A bound variable represented by a deBruijn index.
    Var {
        dbj_idx: u16,
    },
    Sort {
        level: LevelPtr<'a>,
        has_univ_params: bool,
    },
    Const {
        name: NamePtr<'a>,
        levels: LevelsPtr<'a>,
        has_univ_params: bool,
    },
    App {
        fun: ExprPtr<'a>,
        arg: ExprPtr<'a>,
        num_loose_bvars: u16,
        has_fvars: bool,
        has_univ_params: bool,
    },
    Pi {
        binder_name: NamePtr<'a>,
        binder_type: ExprPtr<'a>,
        body: ExprPtr<'a>,
        num_loose_bvars: u16,
        binder_style: BinderStyle,
        has_fvars: bool,
        has_univ_params: bool,
    },
    Lambda {
        binder_name: NamePtr<'a>,
        binder_type: ExprPtr<'a>,
        body: ExprPtr<'a>,
        num_loose_bvars: u16,
        binder_style: BinderStyle,
        has_fvars: bool,
        has_univ_params: bool,
    },
    Let {
        binder_name: NamePtr<'a>,
        binder_type: ExprPtr<'a>,
        val: ExprPtr<'a>,
        body: ExprPtr<'a>,
        num_loose_bvars: u16,
        flags: SubExprFlags,
    },
    /// A free variable with binder information, and either a unique
    /// identifier, or a deBruijn level.
    Local {
        binder_name: NamePtr<'a>,
        binder_type: ExprPtr<'a>,
        id: FVarId,
        binder_style: BinderStyle,
        has_univ_params: bool,
    },
    /// The free variable a `let` binder is opened with while its body's type is inferred, as
    /// Lean's kernel does it (`infer_let` makes a let-declaration fvar instead of substituting
    /// the value): its type is the binder's declared type, and `whnf_core` unfolds it to its
    /// value. The value is part of its identity because deBruijn levels are reused.
    LetLocal {
        binder_name: NamePtr<'a>,
        binder_type: ExprPtr<'a>,
        val: ExprPtr<'a>,
        level: u16,
        has_univ_params: bool,
    },
}

const _: () = assert!(std::mem::size_of::<Expr<'static>>() == 20);

/// Free variable identifiers, which are either unique IDs taken from
/// a monotonically increasing counter, or a deBruijn level.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FVarId {
    DbjLevel(u16),
    Unique(u32),
}

impl<'a> Expr<'a> {
    #[inline]
    pub(crate) fn get_hash(&self) -> u64 {
        match *self {
            Var { dbj_idx } => crate::hash64!(VAR_HASH, dbj_idx),
            Sort { level, .. } => crate::hash64!(SORT_HASH, level),
            Const { name, levels, .. } => crate::hash64!(CONST_HASH, name, levels),
            App { fun, arg, .. } => crate::hash64!(APP_HASH, fun, arg),
            Pi { binder_name, binder_style, binder_type, body, .. } => {
                crate::hash64!(PI_HASH, binder_name, binder_style, binder_type, body)
            }
            Lambda { binder_name, binder_style, binder_type, body, .. } => {
                crate::hash64!(LAMBDA_HASH, binder_name, binder_style, binder_type, body)
            }
            Let { binder_name, binder_type, val, body, flags, .. } => {
                crate::hash64!(LET_HASH, binder_name, binder_type, val, body, flags.nondep())
            }
            Local { binder_name, binder_style, binder_type, id, .. } => {
                crate::hash64!(LOCAL_HASH, binder_name, binder_style, binder_type, id)
            }
            LetLocal { binder_name, binder_type, val, level, .. } => {
                crate::hash64!(LET_LOCAL_HASH, binder_name, binder_type, val, level)
            }
            StringLit { ptr } => crate::hash64!(STRING_LIT_HASH, ptr),
            NatLit { ptr } => crate::hash64!(NAT_LIT_HASH, ptr),
            Proj { ty_name, idx, structure, .. } => crate::hash64!(PROJ_HASH, ty_name, idx, structure),
        }
    }
}
impl<'a> std::hash::Hash for Expr<'a> {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) { state.write_u64(self.get_hash()) }
}

/// The style of this binder (in Lean's vernacular, the brackets used to write it).
/// `(_ : _)` for default, `{_ : _}` for implicit, `{{_ : _}}` for strict implicit,
/// and `[_ : _]` for instance implicit.
///
/// These are only used by the pretty printer, and do not change the behavior of
/// type checking.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Deserialize)]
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

impl<'t, 'p: 't> TcCtx<'t, 'p> {
    pub(crate) fn alpha_eq(&mut self, x: ExprPtr<'t>, y: ExprPtr<'t>) -> bool {
        if x == y {
            return true;
        }
        crate::util::reset_unique_set(&mut self.expr_cache.alpha_eq_visited);
        let mut todo = std::mem::take(&mut self.expr_cache.alpha_eq_todo);
        crate::util::reset_scratch_vec(&mut todo);
        todo.push((x, y));
        let mut eq = true;
        while let Some((x, y)) = todo.pop() {
            if x == y || !self.expr_cache.alpha_eq_visited.insert(SortedPair::new(x, y)) {
                continue
            }
            match self.read_expr_pair(x, y) {
                (Const { name: a, levels: u, .. }, Const { name: b, levels: v, .. }) => {
                    debug_assert!((a != b) || (u != v));
                    eq = false;
                    break;
                },
                (App { fun: f, arg: a, .. }, App { fun: g, arg: b, .. }) => {
                    todo.push((f, g));
                    todo.push((a, b));
                }
                (Lambda { binder_type: a, body: b, .. }, Lambda { binder_type: c, body: d, .. })
                | (Pi { binder_type: a, body: b, .. }, Pi { binder_type: c, body: d, .. }) => {
                    todo.push((a, c));
                    todo.push((b, d));
                }
                (
                    Let { binder_type: a, val: v, body: b, flags: n, .. },
                    Let { binder_type: c, val: w, body: d, flags: m, .. },
                ) if n.nondep() == m.nondep() => {
                    todo.push((a, c));
                    todo.push((v, w));
                    todo.push((b, d));
                }
                (
                    Proj { ty_name: a, idx: i, structure: s, .. },
                    Proj { ty_name: b, idx: j, structure: t, .. },
                ) if a == b && i == j => todo.push((s, t)),
                // De Bruijn levels can be reused with different types in this
                // checker, so a matching free-variable ID alone is insufficient.
                (Local { id: i, binder_type: a, .. }, Local { id: j, binder_type: b, .. }) if i == j => {
                    todo.push((a, b));
                }
                (
                    LetLocal { level: i, binder_type: a, val: v, .. },
                    LetLocal { level: j, binder_type: b, val: w, .. },
                ) if i == j => {
                    todo.push((a, b));
                    todo.push((v, w));
                }
                (Sort { level: a, .. }, Sort { level: b, .. })       => { debug_assert_ne!(a, b); eq = false; break; },
                (Var { dbj_idx: a, .. }, Var { dbj_idx: b, .. })     => { debug_assert_ne!(a, b); eq = false; break; },
                (NatLit { ptr: a, .. }, NatLit { ptr: b, .. })       => { debug_assert_ne!(a, b); eq = false; break; },
                (StringLit { ptr: a, .. }, StringLit { ptr: b, .. }) => { debug_assert_ne!(a, b); eq = false; break; },
                _ => { eq = false; break; },
            }
        }
        self.expr_cache.alpha_eq_todo = todo;
        eq
    }
    
    pub(crate) fn inst_forall_params(&mut self, mut e: ExprPtr<'t>, n: usize, all_args: &[ExprPtr<'t>]) -> ExprPtr<'t> {
        for _ in 0..n {
            if let Pi { body, .. } = self.read_expr(e) {
                e = body
            } else {
                panic!()
            }
        }
        self.inst(e, &all_args[0..n])
    }

    /// Instantiate `e` with the substitutions in `substs`
    pub fn inst(&mut self, e: ExprPtr<'t>, substs: &[ExprPtr<'t>]) -> ExprPtr<'t> {
        if self.num_loose_bvars(e) == 0 || substs.is_empty() {
            return e;
        }
        crate::util::reset_unique_map(&mut self.expr_cache.inst_cache);
        self.inst_aux(e, substs, 0)
    }

    fn inst_aux(&mut self, root: ExprPtr<'t>, substs: &[ExprPtr<'t>], start_offset: u16) -> ExprPtr<'t> {
        use crate::util::pack_expr_u16;
        if self.num_loose_bvars(root) <= start_offset || substs.is_empty() {
            return root;
        }
        let root_key = pack_expr_u16(root, start_offset);
        if let Some(&cached) = self.expr_cache.inst_cache.get(&root_key) {
            return cached;
        }
        let mut stack = std::mem::take(&mut self.expr_cache.inst_stack);
        crate::util::reset_scratch_vec(&mut stack);
        stack.push((root, start_offset, false));
        while let Some((e, offset, ready)) = stack.pop() {
            let key = pack_expr_u16(e, offset);
            if self.expr_cache.inst_cache.contains_key(&key) {
                continue;
            }
            let node = self.read_expr(e);
            if !ready {
                match node {
                    Sort { .. } | Const { .. } | Local { .. } | LetLocal { .. } | StringLit { .. } | NatLit { .. } =>
                        panic!(),
                    Var { dbj_idx, .. } => {
                        debug_assert!(dbj_idx >= offset);
                        let idx = (dbj_idx - offset) as usize;
                        let calcd = if idx < substs.len() {
                            substs[substs.len() - 1 - idx]
                        } else {
                            e
                        };
                        self.expr_cache.inst_cache.insert(key, calcd);
                    }
                    App { fun, arg, .. } => {
                        stack.push((e, offset, true));
                        if self.num_loose_bvars(arg) > offset
                            && !self.expr_cache.inst_cache.contains_key(&pack_expr_u16(arg, offset))
                        {
                            stack.push((arg, offset, false));
                        }
                        if self.num_loose_bvars(fun) > offset
                            && !self.expr_cache.inst_cache.contains_key(&pack_expr_u16(fun, offset))
                        {
                            stack.push((fun, offset, false));
                        }
                    }
                    Pi { binder_type, body, .. } | Lambda { binder_type, body, .. } => {
                        let next_offset = offset + 1;
                        stack.push((e, offset, true));
                        if self.num_loose_bvars(body) > next_offset
                            && !self.expr_cache.inst_cache.contains_key(&pack_expr_u16(body, next_offset))
                        {
                            stack.push((body, next_offset, false));
                        }
                        if self.num_loose_bvars(binder_type) > offset
                            && !self.expr_cache.inst_cache.contains_key(&pack_expr_u16(binder_type, offset))
                        {
                            stack.push((binder_type, offset, false));
                        }
                    }
                    Let { binder_type, val, body, .. } => {
                        let next_offset = offset + 1;
                        stack.push((e, offset, true));
                        if self.num_loose_bvars(body) > next_offset
                            && !self.expr_cache.inst_cache.contains_key(&pack_expr_u16(body, next_offset))
                        {
                            stack.push((body, next_offset, false));
                        }
                        if self.num_loose_bvars(val) > offset
                            && !self.expr_cache.inst_cache.contains_key(&pack_expr_u16(val, offset))
                        {
                            stack.push((val, offset, false));
                        }
                        if self.num_loose_bvars(binder_type) > offset
                            && !self.expr_cache.inst_cache.contains_key(&pack_expr_u16(binder_type, offset))
                        {
                            stack.push((binder_type, offset, false));
                        }
                    }
                    Proj { structure, .. } => {
                        stack.push((e, offset, true));
                        if self.num_loose_bvars(structure) > offset
                            && !self.expr_cache.inst_cache.contains_key(&pack_expr_u16(structure, offset))
                        {
                            stack.push((structure, offset, false));
                        }
                    }
                }
            } else {
                let resolve = |s: &Self, child: ExprPtr<'t>, off: u16| -> ExprPtr<'t> {
                    if s.num_loose_bvars(child) <= off {
                        child
                    } else {
                        s.expr_cache.inst_cache[&pack_expr_u16(child, off)]
                    }
                };
                let calcd = match node {
                    App { fun, arg, .. } => {
                        let new_fun = resolve(self, fun, offset);
                        let new_arg = resolve(self, arg, offset);
                        if new_fun == fun && new_arg == arg {
                            e
                        } else {
                            self.mk_app(new_fun, new_arg)
                        }
                    }
                    Pi { binder_name, binder_style, binder_type, body, .. } => {
                        let new_ty = resolve(self, binder_type, offset);
                        let new_body = resolve(self, body, offset + 1);
                        if new_ty == binder_type && new_body == body {
                            e
                        } else {
                            self.mk_pi(binder_name, binder_style, new_ty, new_body)
                        }
                    }
                    Lambda { binder_name, binder_style, binder_type, body, .. } => {
                        let new_ty = resolve(self, binder_type, offset);
                        let new_body = resolve(self, body, offset + 1);
                        if new_ty == binder_type && new_body == body {
                            e
                        } else {
                            self.mk_lambda(binder_name, binder_style, new_ty, new_body)
                        }
                    }
                    Let { binder_name, binder_type, val, body, flags, .. } => {
                        let new_ty = resolve(self, binder_type, offset);
                        let new_val = resolve(self, val, offset);
                        let new_body = resolve(self, body, offset + 1);
                        if new_ty == binder_type && new_val == val && new_body == body {
                            e
                        } else {
                            self.mk_let(binder_name, new_ty, new_val, new_body, flags.nondep())
                        }
                    }
                    Proj { ty_name, idx, structure, .. } => {
                        let new_s = resolve(self, structure, offset);
                        if new_s == structure {
                            e
                        } else {
                            self.mk_proj(ty_name, idx as usize, new_s)
                        }
                    }
                    _ => unreachable!(),
                };
                self.expr_cache.inst_cache.insert(key, calcd);
            }
        }
        self.expr_cache.inst_stack = stack;
        self.expr_cache.inst_cache[&root_key]
    }

    /// From `e[x_1..x_n/v_1..v_n]`, abstract and re-inst, creating `e[y_1..y_n/v_1..v_n]`.
    pub(crate) fn replace_params(
        &mut self,
        e: ExprPtr<'t>,
        ingoing: &[ExprPtr<'t>],
        outgoing: &[ExprPtr<'t>],
    ) -> ExprPtr<'t> {
        let e = self.abstr(e, outgoing);
        self.inst(e, ingoing)
    }

    /// Abstraction with deBruijn levels instead of unique identifiers.
    fn abstr_aux_levels(&mut self, root: ExprPtr<'t>, start_pos: u16, start_binders: u16) -> ExprPtr<'t> {
        if !self.has_fvars(root) {
            return root;
        }
        if let Some(&cached) = self
            .expr_cache
            .abstr_cache_levels
            .get(&(root, start_pos, start_binders))
        {
            return cached;
        }
        let mut stack = std::mem::take(&mut self.expr_cache.abstr_levels_stack);
        crate::util::reset_scratch_vec(&mut stack);
        stack.push((root, start_binders, false));
        while let Some((e, num_open_binders, ready)) = stack.pop() {
            if self
                .expr_cache
                .abstr_cache_levels
                .contains_key(&(e, start_pos, num_open_binders))
            {
                continue;
            }
            let node = self.read_expr(e);
            if !ready {
                match node {
                    Local { id: FVarId::DbjLevel(serial), .. } => {
                        let calcd = if serial < start_pos {
                            e
                        } else {
                            self.fvar_to_bvar(num_open_binders, serial)
                        };
                        self.expr_cache
                            .abstr_cache_levels
                            .insert((e, start_pos, num_open_binders), calcd);
                    }
                    Local { id: FVarId::Unique(..), .. } => {
                        self.expr_cache
                            .abstr_cache_levels
                            .insert((e, start_pos, num_open_binders), e);
                    }
                    LetLocal { level, .. } => {
                        let calcd = if level < start_pos { e } else { self.fvar_to_bvar(num_open_binders, level) };
                        self.expr_cache.abstr_cache_levels.insert((e, start_pos, num_open_binders), calcd);
                    }
                    App { fun, arg, .. } => {
                        stack.push((e, num_open_binders, true));
                        if self.has_fvars(arg)
                            && !self
                                .expr_cache
                                .abstr_cache_levels
                                .contains_key(&(arg, start_pos, num_open_binders))
                        {
                            stack.push((arg, num_open_binders, false));
                        }
                        if self.has_fvars(fun)
                            && !self
                                .expr_cache
                                .abstr_cache_levels
                                .contains_key(&(fun, start_pos, num_open_binders))
                        {
                            stack.push((fun, num_open_binders, false));
                        }
                    }
                    Pi { binder_type, body, .. } | Lambda { binder_type, body, .. } => {
                        let next_binders = num_open_binders + 1;
                        stack.push((e, num_open_binders, true));
                        if self.has_fvars(body)
                            && !self
                                .expr_cache
                                .abstr_cache_levels
                                .contains_key(&(body, start_pos, next_binders))
                        {
                            stack.push((body, next_binders, false));
                        }
                        if self.has_fvars(binder_type)
                            && !self
                                .expr_cache
                                .abstr_cache_levels
                                .contains_key(&(binder_type, start_pos, num_open_binders))
                        {
                            stack.push((binder_type, num_open_binders, false));
                        }
                    }
                    Let { binder_type, val, body, .. } => {
                        let next_binders = num_open_binders + 1;
                        stack.push((e, num_open_binders, true));
                        if self.has_fvars(body)
                            && !self
                                .expr_cache
                                .abstr_cache_levels
                                .contains_key(&(body, start_pos, next_binders))
                        {
                            stack.push((body, next_binders, false));
                        }
                        if self.has_fvars(val)
                            && !self
                                .expr_cache
                                .abstr_cache_levels
                                .contains_key(&(val, start_pos, num_open_binders))
                        {
                            stack.push((val, num_open_binders, false));
                        }
                        if self.has_fvars(binder_type)
                            && !self
                                .expr_cache
                                .abstr_cache_levels
                                .contains_key(&(binder_type, start_pos, num_open_binders))
                        {
                            stack.push((binder_type, num_open_binders, false));
                        }
                    }
                    Proj { structure, .. } => {
                        stack.push((e, num_open_binders, true));
                        if self.has_fvars(structure)
                            && !self
                                .expr_cache
                                .abstr_cache_levels
                                .contains_key(&(structure, start_pos, num_open_binders))
                        {
                            stack.push((structure, num_open_binders, false));
                        }
                    }
                    StringLit { .. } | NatLit { .. } => panic!(),
                    Var { .. } | Sort { .. } | Const { .. } => panic!("should flag as no locals"),
                }
            } else {
                let resolve = |s: &Self, child: ExprPtr<'t>, nb: u16| -> ExprPtr<'t> {
                    if !s.has_fvars(child) {
                        child
                    } else {
                        s.expr_cache.abstr_cache_levels[&(child, start_pos, nb)]
                    }
                };
                let calcd = match node {
                    App { fun, arg, .. } => {
                        let new_fun = resolve(self, fun, num_open_binders);
                        let new_arg = resolve(self, arg, num_open_binders);
                        if new_fun == fun && new_arg == arg {
                            e
                        } else {
                            self.mk_app(new_fun, new_arg)
                        }
                    }
                    Pi { binder_name, binder_style, binder_type, body, .. } => {
                        let new_ty = resolve(self, binder_type, num_open_binders);
                        let new_body = resolve(self, body, num_open_binders + 1);
                        if new_ty == binder_type && new_body == body {
                            e
                        } else {
                            self.mk_pi(binder_name, binder_style, new_ty, new_body)
                        }
                    }
                    Lambda { binder_name, binder_style, binder_type, body, .. } => {
                        let new_ty = resolve(self, binder_type, num_open_binders);
                        let new_body = resolve(self, body, num_open_binders + 1);
                        if new_ty == binder_type && new_body == body {
                            e
                        } else {
                            self.mk_lambda(binder_name, binder_style, new_ty, new_body)
                        }
                    }
                    Let { binder_name, binder_type, val, body, flags, .. } => {
                        let new_ty = resolve(self, binder_type, num_open_binders);
                        let new_val = resolve(self, val, num_open_binders);
                        let new_body = resolve(self, body, num_open_binders + 1);
                        if new_ty == binder_type && new_val == val && new_body == body {
                            e
                        } else {
                            self.mk_let(binder_name, new_ty, new_val, new_body, flags.nondep())
                        }
                    }
                    Proj { ty_name, idx, structure, .. } => {
                        let new_s = resolve(self, structure, num_open_binders);
                        if new_s == structure {
                            e
                        } else {
                            self.mk_proj(ty_name, idx as usize, new_s)
                        }
                    }
                    _ => unreachable!(),
                };
                self.expr_cache
                    .abstr_cache_levels
                    .insert((e, start_pos, num_open_binders), calcd);
            }
        }
        self.expr_cache.abstr_levels_stack = stack;
        self.expr_cache.abstr_cache_levels[&(root, start_pos, start_binders)]
    }

    pub fn abstr_levels(&mut self, e: ExprPtr<'t>, start_pos: u16) -> ExprPtr<'t> {
        if !self.has_fvars(e) {
            return e;
        }
        crate::util::reset_scratch_map(&mut self.expr_cache.abstr_cache_levels);
        self.abstr_aux_levels(e, start_pos, self.dbj_level_counter)
    }

    fn abstr_aux(&mut self, root: ExprPtr<'t>, locals: &[ExprPtr<'t>], start_offset: u16) -> ExprPtr<'t> {
        use crate::util::pack_expr_u16;
        if !self.has_fvars(root) || locals.is_empty() {
            return root;
        }
        let root_key = pack_expr_u16(root, start_offset);
        if let Some(&cached) = self.expr_cache.abstr_cache.get(&root_key) {
            return cached;
        }
        let mut stack = std::mem::take(&mut self.expr_cache.abstr_stack);
        crate::util::reset_scratch_vec(&mut stack);
        stack.push((root, start_offset, false));
        while let Some((e, offset, ready)) = stack.pop() {
            let key = pack_expr_u16(e, offset);
            if self.expr_cache.abstr_cache.contains_key(&key) {
                continue;
            }
            let node = self.read_expr(e);
            if !ready {
                match node {
                    Local { .. } | LetLocal { .. } => {
                        let calcd = locals
                            .iter()
                            .rev()
                            .position(|x| *x == e)
                            .map(|pos| self.mk_var(u16::try_from(pos).unwrap() + offset))
                            .unwrap_or(e);
                        self.expr_cache.abstr_cache.insert(key, calcd);
                    }
                    App { fun, arg, .. } => {
                        stack.push((e, offset, true));
                        if self.has_fvars(arg) && !self.expr_cache.abstr_cache.contains_key(&pack_expr_u16(arg, offset)) {
                            stack.push((arg, offset, false));
                        }
                        if self.has_fvars(fun) && !self.expr_cache.abstr_cache.contains_key(&pack_expr_u16(fun, offset)) {
                            stack.push((fun, offset, false));
                        }
                    }
                    Pi { binder_type, body, .. } | Lambda { binder_type, body, .. } => {
                        let next_offset = offset + 1;
                        stack.push((e, offset, true));
                        if self.has_fvars(body)
                            && !self.expr_cache.abstr_cache.contains_key(&pack_expr_u16(body, next_offset))
                        {
                            stack.push((body, next_offset, false));
                        }
                        if self.has_fvars(binder_type)
                            && !self.expr_cache.abstr_cache.contains_key(&pack_expr_u16(binder_type, offset))
                        {
                            stack.push((binder_type, offset, false));
                        }
                    }
                    Let { binder_type, val, body, .. } => {
                        let next_offset = offset + 1;
                        stack.push((e, offset, true));
                        if self.has_fvars(body)
                            && !self.expr_cache.abstr_cache.contains_key(&pack_expr_u16(body, next_offset))
                        {
                            stack.push((body, next_offset, false));
                        }
                        if self.has_fvars(val) && !self.expr_cache.abstr_cache.contains_key(&pack_expr_u16(val, offset)) {
                            stack.push((val, offset, false));
                        }
                        if self.has_fvars(binder_type)
                            && !self.expr_cache.abstr_cache.contains_key(&pack_expr_u16(binder_type, offset))
                        {
                            stack.push((binder_type, offset, false));
                        }
                    }
                    Proj { structure, .. } => {
                        stack.push((e, offset, true));
                        if self.has_fvars(structure)
                            && !self.expr_cache.abstr_cache.contains_key(&pack_expr_u16(structure, offset))
                        {
                            stack.push((structure, offset, false));
                        }
                    }
                    StringLit { .. } | NatLit { .. } => panic!(),
                    Var { .. } | Sort { .. } | Const { .. } => panic!("should flag as no locals"),
                }
            } else {
                let resolve = |s: &Self, child: ExprPtr<'t>, off: u16| -> ExprPtr<'t> {
                    if !s.has_fvars(child) {
                        child
                    } else {
                        s.expr_cache.abstr_cache[&pack_expr_u16(child, off)]
                    }
                };
                let calcd = match node {
                    App { fun, arg, .. } => {
                        let new_fun = resolve(self, fun, offset);
                        let new_arg = resolve(self, arg, offset);
                        if new_fun == fun && new_arg == arg {
                            e
                        } else {
                            self.mk_app(new_fun, new_arg)
                        }
                    }
                    Pi { binder_name, binder_style, binder_type, body, .. } => {
                        let new_ty = resolve(self, binder_type, offset);
                        let new_body = resolve(self, body, offset + 1);
                        if new_ty == binder_type && new_body == body {
                            e
                        } else {
                            self.mk_pi(binder_name, binder_style, new_ty, new_body)
                        }
                    }
                    Lambda { binder_name, binder_style, binder_type, body, .. } => {
                        let new_ty = resolve(self, binder_type, offset);
                        let new_body = resolve(self, body, offset + 1);
                        if new_ty == binder_type && new_body == body {
                            e
                        } else {
                            self.mk_lambda(binder_name, binder_style, new_ty, new_body)
                        }
                    }
                    Let { binder_name, binder_type, val, body, flags, .. } => {
                        let new_ty = resolve(self, binder_type, offset);
                        let new_val = resolve(self, val, offset);
                        let new_body = resolve(self, body, offset + 1);
                        if new_ty == binder_type && new_val == val && new_body == body {
                            e
                        } else {
                            self.mk_let(binder_name, new_ty, new_val, new_body, flags.nondep())
                        }
                    }
                    Proj { ty_name, idx, structure, .. } => {
                        let new_s = resolve(self, structure, offset);
                        if new_s == structure {
                            e
                        } else {
                            self.mk_proj(ty_name, idx as usize, new_s)
                        }
                    }
                    _ => unreachable!(),
                };
                self.expr_cache.abstr_cache.insert(key, calcd);
            }
        }
        self.expr_cache.abstr_stack = stack;
        self.expr_cache.abstr_cache[&root_key]
    }

    /// Abstraction of unique identifiers; replaces free variables with the appropriate
    /// bound variable, if the free variable is in `locals`.
    pub fn abstr(&mut self, e: ExprPtr<'t>, locals: &[ExprPtr<'t>]) -> ExprPtr<'t> {
        if !self.has_fvars(e) || locals.is_empty() {
            return e;
        }
        crate::util::reset_unique_map(&mut self.expr_cache.abstr_cache);
        self.abstr_aux(e, locals, 0u16)
    }

    fn subst_aux(&mut self, root: ExprPtr<'t>, ks: LevelsPtr<'t>, vs: LevelsPtr<'t>) -> ExprPtr<'t> {
        if !self.has_univ_params(root) {
            return root;
        }
        if let Some(&cached) = self.expr_cache.subst_cache.get(&(root, ks, vs)) {
            return cached;
        }
        let mut stack = std::mem::take(&mut self.expr_cache.subst_stack);
        crate::util::reset_scratch_vec(&mut stack);
        stack.push((root, false));
        while let Some((e, ready)) = stack.pop() {
            if self.expr_cache.subst_cache.contains_key(&(e, ks, vs)) {
                continue;
            }
            let node = self.read_expr(e);
            if !ready {
                match node {
                    Var { .. } | NatLit { .. } | StringLit { .. } => {
                        self.expr_cache.subst_cache.insert((e, ks, vs), e);
                    }
                    Sort { level, .. } => {
                        let new_level = self.subst_level(level, ks, vs);
                        let res = if new_level == level { e } else { self.mk_sort(new_level) };
                        self.expr_cache.subst_cache.insert((e, ks, vs), res);
                    }
                    Const { name, levels, .. } => {
                        let new_levels = self.subst_levels(levels, ks, vs);
                        let res = if new_levels == levels { e } else { self.mk_const(name, new_levels) };
                        self.expr_cache.subst_cache.insert((e, ks, vs), res);
                    }
                    App { fun, arg, .. } => {
                        stack.push((e, true));
                        if self.has_univ_params(arg) && !self.expr_cache.subst_cache.contains_key(&(arg, ks, vs)) {
                            stack.push((arg, false));
                        }
                        if self.has_univ_params(fun) && !self.expr_cache.subst_cache.contains_key(&(fun, ks, vs)) {
                            stack.push((fun, false));
                        }
                    }
                    Pi { binder_type, body, .. } | Lambda { binder_type, body, .. } => {
                        stack.push((e, true));
                        if self.has_univ_params(body) && !self.expr_cache.subst_cache.contains_key(&(body, ks, vs)) {
                            stack.push((body, false));
                        }
                        if self.has_univ_params(binder_type)
                            && !self.expr_cache.subst_cache.contains_key(&(binder_type, ks, vs))
                        {
                            stack.push((binder_type, false));
                        }
                    }
                    Let { binder_type, val, body, .. } => {
                        stack.push((e, true));
                        if self.has_univ_params(body) && !self.expr_cache.subst_cache.contains_key(&(body, ks, vs)) {
                            stack.push((body, false));
                        }
                        if self.has_univ_params(val) && !self.expr_cache.subst_cache.contains_key(&(val, ks, vs)) {
                            stack.push((val, false));
                        }
                        if self.has_univ_params(binder_type)
                            && !self.expr_cache.subst_cache.contains_key(&(binder_type, ks, vs))
                        {
                            stack.push((binder_type, false));
                        }
                    }
                    Local { .. } | LetLocal { .. } => panic!("level substitution should not find locals"),
                    Proj { structure, .. } => {
                        stack.push((e, true));
                        if self.has_univ_params(structure)
                            && !self.expr_cache.subst_cache.contains_key(&(structure, ks, vs))
                        {
                            stack.push((structure, false));
                        }
                    }
                }
            } else {
                let resolve = |s: &Self, child: ExprPtr<'t>| -> ExprPtr<'t> {
                    if !s.has_univ_params(child) {
                        child
                    } else {
                        s.expr_cache.subst_cache[&(child, ks, vs)]
                    }
                };
                let r = match node {
                    App { fun, arg, .. } => {
                        let new_fun = resolve(self, fun);
                        let new_arg = resolve(self, arg);
                        if new_fun == fun && new_arg == arg {
                            e
                        } else {
                            self.mk_app(new_fun, new_arg)
                        }
                    }
                    Pi { binder_name, binder_style, binder_type, body, .. } => {
                        let new_ty = resolve(self, binder_type);
                        let new_body = resolve(self, body);
                        if new_ty == binder_type && new_body == body {
                            e
                        } else {
                            self.mk_pi(binder_name, binder_style, new_ty, new_body)
                        }
                    }
                    Lambda { binder_name, binder_style, binder_type, body, .. } => {
                        let new_ty = resolve(self, binder_type);
                        let new_body = resolve(self, body);
                        if new_ty == binder_type && new_body == body {
                            e
                        } else {
                            self.mk_lambda(binder_name, binder_style, new_ty, new_body)
                        }
                    }
                    Let { binder_name, binder_type, val, body, flags, .. } => {
                        let new_ty = resolve(self, binder_type);
                        let new_val = resolve(self, val);
                        let new_body = resolve(self, body);
                        if new_ty == binder_type && new_val == val && new_body == body {
                            e
                        } else {
                            self.mk_let(binder_name, new_ty, new_val, new_body, flags.nondep())
                        }
                    }
                    Proj { ty_name, idx, structure, .. } => {
                        let new_s = resolve(self, structure);
                        if new_s == structure {
                            e
                        } else {
                            self.mk_proj(ty_name, idx as usize, new_s)
                        }
                    }
                    _ => unreachable!(),
                };
                self.expr_cache.subst_cache.insert((e, ks, vs), r);
            }
        }
        self.expr_cache.subst_stack = stack;
        self.expr_cache.subst_cache[&(root, ks, vs)]
    }

    pub fn subst_expr_levels(&mut self, e: ExprPtr<'t>, ks: LevelsPtr<'t>, vs: LevelsPtr<'t>) -> ExprPtr<'t> {
        let ks_len = self.read_levels_slice(ks).len();
        assert_eq!(ks_len, self.read_levels_slice(vs).len());
        assert!(!self.has_fvars(e), "level substitution should not find locals");
        if ks_len == 0 || ks == vs || !self.has_univ_params(e) {
            return e;
        }
        if let Some(cached) = self.expr_cache.dsubst_cache.get(&(e, ks, vs)).copied() {
            return cached;
        }
        crate::util::reset_scratch_map(&mut self.expr_cache.subst_cache);
        let out = self.subst_aux(e, ks, vs);
        self.expr_cache.dsubst_cache.insert((e, ks, vs), out);
        out
    }

    pub(crate) fn subst_declar_info_levels(
        &mut self,
        info: crate::env::DeclarInfo<'t>,
        in_vals: LevelsPtr<'t>,
    ) -> ExprPtr<'t> {
        self.subst_expr_levels(info.ty, info.uparams, in_vals)
    }

    pub fn num_args(&self, e: ExprPtr<'t>) -> usize {
        let (mut cursor, mut num_args) = (e, 0);
        while let App { fun, .. } = self.read_expr(cursor) {
            cursor = fun;
            num_args += 1;
        }
        num_args
    }

    /// From `f a_0 .. a_N`, return `f`
    pub fn unfold_apps_fun(&self, mut e: ExprPtr<'t>) -> ExprPtr<'t> {
        while let App { fun, .. } = self.read_expr(e) {
            e = fun;
        }
        e
    }

    /// From `f a_0 .. a_N`, return `(f, [a_0, ..a_N])` using a stack-inline buffer for `<= 8` args.
    pub fn unfold_apps(&self, mut e: ExprPtr<'t>) -> (ExprPtr<'t>, AppArgs<'t>) {
        let mut args = AppArgs::new();
        while let App { fun, arg, .. } = self.read_expr(e) {
            e = fun;
            args.push(arg);
        }
        args.reverse();
        (e, args)
    }

    /// If this is a const application, return (Const {..}, name, levels, args)
    pub fn unfold_const_apps(
        &self,
        e: ExprPtr<'t>,
    ) -> Option<(ExprPtr<'t>, NamePtr<'t>, LevelsPtr<'t>, AppArgs<'t>)> {
        let (f, args) = self.unfold_apps(e);
        match self.read_expr(f) {
            Const { name, levels, .. } => Some((f, name, levels, args)),
            _ => None,
        }
    }
    /// If this is an application of `Const(name, levels)`, return `(name, levels)`
    pub fn try_const_info(&self, e: ExprPtr<'t>) -> Option<(NamePtr<'t>, LevelsPtr<'t>)> {
        match self.read_expr(e) {
            Const { name, levels, .. } => Some((name, levels)),
            _ => None,
        }
    }

    pub(crate) fn unfold_apps_stack(&self, mut e: ExprPtr<'t>) -> (ExprPtr<'t>, Vec<ExprPtr<'t>>) {
        let mut args = Vec::new();
        while let App { fun, arg, .. } = self.read_expr(e) {
            args.push(arg);
            e = fun;
        }
        (e, args)
    }

    pub(crate) fn unfold_apps_stack_args(&self, mut e: ExprPtr<'t>) -> (ExprPtr<'t>, AppArgs<'t>) {
        let mut args = AppArgs::new();
        while let App { fun, arg, .. } = self.read_expr(e) {
            args.push(arg);
            e = fun;
        }
        (e, args)
    }

    pub fn foldl_apps(&mut self, mut fun: ExprPtr<'t>, args: impl Iterator<Item = ExprPtr<'t>>) -> ExprPtr<'t> {
        for arg in args {
            fun = self.mk_app(fun, arg);
        }
        fun
    }

    pub(crate) fn abstr_pis<I>(&mut self, binders: I, body: ExprPtr<'t>) -> ExprPtr<'t>
    where
        I: Iterator<Item = ExprPtr<'t>>, {
        let binders: Vec<ExprPtr<'t>> = binders.collect();
        self.abstr_pi_telescope(&binders, body)
    }

    pub(crate) fn abstr_pi(&mut self, binder: ExprPtr<'t>, body: ExprPtr<'t>) -> ExprPtr<'t> {
        match self.read_expr(binder) {
            Local { binder_name, binder_style, binder_type, .. } => {
                let body = self.abstr(body, &[binder]);
                self.mk_pi(binder_name, binder_style, binder_type, body)
            }
            _ => unreachable!("Cannot apply pi with non-local domain type"),
        }
    }

    pub(crate) fn is_nat_zero(&mut self, e: ExprPtr<'t>) -> bool {
        match self.read_expr(e) {
            Const { .. } => self.c_nat_zero() == Some(e),
            NatLit { ptr, .. } => self.read_bignum(ptr).map(|n| n.is_zero()).unwrap_or(false),
            _ => false,
        }
    }

    pub(crate) fn pred_of_nat_succ(&mut self, e: ExprPtr<'t>) -> Option<ExprPtr<'t>> {
        match self.read_expr(e) {
            App { fun, arg, .. } if self.c_nat_succ() == Some(fun) => Some(arg),
            NatLit { ptr, .. } => {
                let n = self.read_bignum(ptr)?;
                if n.is_zero() {
                    None
                } else {
                    self.mk_nat_lit_quick(n - 1u8)
                }
            }
            _ => None,
        }
    }

    /// Used in iota reduction (`reduce_rec`) to turn a bignum
    /// either `Nat.zero`, or `App (Nat.succ) (bignum - 1)`; in order to do iota reduction,
    /// we need to know what constructor the major premise comes from.
    pub(crate) fn nat_lit_to_constructor(&mut self, n: BigUintPtr<'t>) -> Option<ExprPtr<'t>> {
        assert!(self.export_file.config.nat_extension);
        let n = self.read_bignum(n).unwrap();
        if n.is_zero() {
            self.c_nat_zero()
        } else {
            let pred = self.alloc_bignum(core::ops::Sub::sub(n, 1u8)).unwrap();
            let pred = self.mk_nat_lit(pred).unwrap();
            let succ_c = self.c_nat_succ()?;
            Some(self.mk_app(succ_c, pred))
        }
    }
    
    /// Return `true` iff `e` is an application of `@eagerReduce A a`
    pub(crate) fn is_eager_reduce_app(&self, e: ExprPtr<'t>) -> bool {
        if let App {fun, ..} = self.read_expr(e) {
            if let App {fun, ..} = self.read_expr(fun) {
                if let Const {name, ..} = self.read_expr(fun) {
                    return self.export_file.name_cache.eager_reduce == Some(name)
                }
            }
        }
        false
    }

    /// Convert a string literal to `String.ofList <| List.cons (Char.ofNat _) .. List.nil`
    pub(crate) fn str_lit_to_constructor(&mut self, s: StringPtr<'t>) -> Option<ExprPtr<'t>> {
        if (!self.export_file.config.string_extension) || (!self.export_file.config.nat_extension) {
            return None
        }
        let zero = self.zero();
        let empty_levels = self.alloc_levels_slice(&[]);
        let tyzero_levels = self.alloc_levels_slice(&[zero]);
        // Const(Char, [])
        let c_char = self.mk_const(self.export_file.name_cache.char?, empty_levels);
        // Const(Char.ofNat, [])
        let c_char_of_nat = self.mk_const(self.export_file.name_cache.char_of_nat?, empty_levels);
        // @List.nil.{0} Char
        let c_list_nil_char = {
            let f = self.mk_const(self.export_file.name_cache.list_nil?, tyzero_levels);
            self.mk_app(f, c_char)
        };
        // @List.cons.{0} Char
        let c_list_cons_char = {
            let f = self.mk_const(self.export_file.name_cache.list_cons?, tyzero_levels);
            self.mk_app(f, c_char)
        };
        let mut out = c_list_nil_char;
        let s_owned = self.read_string(s).to_owned();
        for c in s_owned.chars().rev() {
            let bignum = self.alloc_bignum(BigUint::from(c as u32)).unwrap();
            let bignum = self.mk_nat_lit(bignum).unwrap();
            // Char.ofNat (c as u32)
            let x = self.mk_app(c_char_of_nat, bignum);
            // List.cons (Char.ofNat u32)
            let y = self.mk_app(c_list_cons_char, x);
            // (List.cons (Char.ofNat u32)) xs
            out = self.mk_app(y, out);
        }
        let string_of_list_const = self.mk_const(self.export_file.name_cache.string_of_list?, empty_levels);
        Some(self.mk_app(string_of_list_const, out))
    }

    /// If `e` is a NatLit, or `Const Nat.zero []`, return the appropriate Bignum.
    pub(crate) fn get_bignum_from_expr(&mut self, e: ExprPtr<'t>) -> Option<BigUint> {
        if let NatLit { ptr, .. } = self.read_expr(e) {
            self.read_bignum(ptr).cloned()
        } else if Some(e) == self.c_nat_zero() {
            Some(BigUint::zero())
        } else {
            None
        }
    }

    pub(crate) fn get_bignum_succ_from_expr(&mut self, e: ExprPtr<'t>) -> Option<ExprPtr<'t>> {
        if let NatLit { ptr, .. } = self.read_expr(e) {
            self.mk_nat_lit_quick(self.read_bignum(ptr)? + 1usize)
        } else if Some(e) == self.c_nat_zero() {
            self.mk_nat_lit_quick(BigUint::zero() + 1usize)
        } else {
            None
        }
    }

    /// Return the expression representing either `true` or `false`
    pub(crate) fn bool_to_expr(&mut self, b: bool) -> Option<ExprPtr<'t>> {
        if b {
            self.c_bool_true()
        } else {
            self.c_bool_false()
        }
    }

    pub(crate) fn c_bool_true(&mut self) -> Option<ExprPtr<'t>> {
        if let Some(p) = self.export_file.const_cache.c_bool_true {
            return Some(p);
        }
        let n = self.export_file.name_cache.bool_true?;
        let levels = self.alloc_levels_slice(&[]);
        Some(self.mk_const(n, levels))
    }

    pub(crate) fn c_bool_false(&mut self) -> Option<ExprPtr<'t>> {
        if let Some(p) = self.export_file.const_cache.c_bool_false {
            return Some(p);
        }
        let n = self.export_file.name_cache.bool_false?;
        let levels = self.alloc_levels_slice(&[]);
        Some(self.mk_const(n, levels))
    }

    pub(crate) fn c_nat_zero(&mut self) -> Option<ExprPtr<'t>> {
        if let Some(p) = self.export_file.const_cache.c_nat_zero {
            return Some(p);
        }
        let n = self.export_file.name_cache.nat_zero?;
        let levels = self.alloc_levels_slice(&[]);
        Some(self.mk_const(n, levels))
    }

    pub(crate) fn c_nat_succ(&mut self) -> Option<ExprPtr<'t>> {
        if let Some(p) = self.export_file.const_cache.c_nat_succ {
            return Some(p);
        }
        let n = self.export_file.name_cache.nat_succ?;
        let levels = self.alloc_levels_slice(&[]);
        Some(self.mk_const(n, levels))
    }

    /// Make `Const("Nat", [])`
    pub(crate) fn nat_type(&mut self) -> Option<ExprPtr<'t>> {
        if let Some(p) = self.export_file.const_cache.nat_type {
            return Some(p);
        }
        let n = self.export_file.name_cache.nat?;
        let levels = self.alloc_levels_slice(&[]);
        Some(self.mk_const(n, levels))
    }

    /// Make `Const("String", [])`
    pub(crate) fn string_type(&mut self) -> Option<ExprPtr<'t>> {
        if let Some(p) = self.export_file.const_cache.string_type {
            return Some(p);
        }
        let n = self.export_file.name_cache.string?;
        let levels = self.alloc_levels_slice(&[]);
        Some(self.mk_const(n, levels))
    }

    /// Abstract `e` with the binders in `binders`, creating a lambda
    /// telescope while backing out.
    ///
    /// `[a, b, c], e` ~> `(fun (a b c) => e)`
    pub(crate) fn abstr_lambda_telescope(&mut self, binders: &[ExprPtr<'t>], e: ExprPtr<'t>) -> ExprPtr<'t> {
        self.abstr_telescope(binders, e, false)
    }

    /// The telescope over `binders`, in one pass over `e` (and one over each binder's type, for
    /// the binders before it) instead of one pass over the whole term per binder, which is
    /// quadratic: a large mutual inductive's recursor rules have dozens of binders.
    fn abstr_telescope(&mut self, binders: &[ExprPtr<'t>], e: ExprPtr<'t>, pi: bool) -> ExprPtr<'t> {
        let mut e = self.abstr(e, binders);
        for i in (0..binders.len()).rev() {
            let Local { binder_name, binder_style, binder_type, .. } = self.read_expr(binders[i]) else {
                unreachable!("Cannot make a telescope over a non-local")
            };
            let binder_type = self.abstr(binder_type, &binders[..i]);
            e = if pi {
                self.mk_pi(binder_name, binder_style, binder_type, e)
            } else {
                self.mk_lambda(binder_name, binder_style, binder_type, e)
            };
        }
        e
    }

    /// Abstract `e` with the binders in `binders`, creating a pi 
    /// telescope while backing out.
    ///
    /// `[a, b, c], e` ~> `(Pi (a b c) => e)`
    pub(crate) fn abstr_pi_telescope(&mut self, binders: &[ExprPtr<'t>], e: ExprPtr<'t>) -> ExprPtr<'t> {
        self.abstr_telescope(binders, e, true)
    }

    pub(crate) fn has_nested_pfx(&self, e: ExprPtr<'t>, nested_pfx: NamePtr<'t>) -> bool {
        debug_assert_eq!("_nested", format!("{:?}", self.debug_print(nested_pfx)));
        self.find_e(e, |eprime| {
            match self.read_expr(eprime) {
                Const {name, ..} | Proj {ty_name: name, ..} => self.get_pfx(name) == nested_pfx,
                _ => false
            }
        })
    }

    pub(crate) fn find_e<F>(&self, e: ExprPtr<'t>, pred: F) -> bool
    where
        F: FnOnce(ExprPtr<'t>) -> bool + Copy,
    {
        let mut seen = crate::util::new_fx_hash_set();
        let mut stack = vec![e];
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            if pred(cur) {
                return true;
            }
            match self.read_expr(cur) {
                Var { .. } | Sort { .. } | NatLit { .. } | StringLit { .. } | Const { .. } => {}
                App { fun, arg, .. } => {
                    stack.push(arg);
                    stack.push(fun);
                }
                Pi { binder_type, body, .. } | Lambda { binder_type, body, .. } => {
                    stack.push(body);
                    stack.push(binder_type);
                }
                Let { binder_type, val, body, .. } => {
                    stack.push(body);
                    stack.push(val);
                    stack.push(binder_type);
                }
                Local { binder_type, .. } => stack.push(binder_type),
                LetLocal { binder_type, val, .. } => {
                    stack.push(val);
                    stack.push(binder_type);
                }
                Proj { structure, .. } => stack.push(structure),
            }
        }
        false
    }

    pub(crate) fn find_const<F>(&self, e: ExprPtr<'t>, pred: F) -> bool
    where
        F: FnOnce(NamePtr<'t>) -> bool + Copy,
    {
        let mut seen = crate::util::new_fx_hash_set();
        let mut stack = vec![e];
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            match self.read_expr(cur) {
                Var { .. } | Sort { .. } | NatLit { .. } | StringLit { .. } => {}
                Const { name, .. } => {
                    if pred(name) {
                        return true;
                    }
                }
                App { fun, arg, .. } => {
                    stack.push(arg);
                    stack.push(fun);
                }
                Pi { binder_type, body, .. } | Lambda { binder_type, body, .. } => {
                    stack.push(body);
                    stack.push(binder_type);
                }
                Let { binder_type, val, body, .. } => {
                    stack.push(body);
                    stack.push(val);
                    stack.push(binder_type);
                }
                Local { binder_type, .. } => stack.push(binder_type),
                LetLocal { binder_type, val, .. } => {
                    stack.push(val);
                    stack.push(binder_type);
                }
                Proj { structure, .. } => stack.push(structure),
            }
        }
        false
    }

    /// Return the number of leading `Pi` binders on this expression.
    pub(crate) fn pi_telescope_size(&self, mut e: ExprPtr<'t>) -> u16 {
        let mut size = 0u16;
        while let Pi { body, .. } = self.read_expr(e) {
            size += 1;
            e = body;
        }
        size
    }

    /// Is this expression `Sort(Level::Zero)`?
    pub(crate) fn prop(&mut self) -> ExprPtr<'t> { self.mk_sort(self.zero()) }

    pub fn get_nth_pi_binder(&self, mut e: ExprPtr<'t>, n: usize) -> Option<ExprPtr<'t>> {
        for _ in 0.. n {
            match self.read_expr(e) {
                Pi {body, ..} => { e = body; },
                _ => return None
            }
        }
        match self.read_expr(e) {
            Pi {binder_type, ..} => Some(binder_type),
            _ => None
        }
    }

    /// Get the name of the inductive type which is the major premise for this recursor
    /// by finding the correct binder in the recursor's type.
    pub fn get_major_induct(&self, rec: &crate::env::RecursorData<'t>) -> Option<NamePtr<'t>> {
        match self.get_nth_pi_binder(rec.info.ty, rec.major_idx()).map(|x| self.read_expr(self.unfold_apps_fun(x))) {
            Some(Const {name, ..}) => Some(name),
            _ => None
        }
    }
    
    /// The number of "loose" bound variables, which is the number of bound variables
    /// in an expression which are boudn by something above it.
    pub(crate) fn num_loose_bvars(&self, e: ExprPtr<'t>) -> u16 { self.read_expr(e).num_loose_bvars() }

    pub(crate) fn has_fvars(&self, e: ExprPtr<'t>) -> bool { self.read_expr(e).has_fvars() }

    pub(crate) fn has_univ_params(&self, e: ExprPtr<'t>) -> bool { self.read_expr(e).has_univ_params() }

    pub(crate) fn collect_uparams(&self, e: ExprPtr<'t>) -> FxHashSet<LevelPtr<'t>> {
        assert!(!self.has_fvars(e));
        let mut params = new_fx_hash_set();
        if !self.has_univ_params(e) {
            return params;
        }
        let mut seen = new_fx_hash_set();
        let mut stack = vec![e];
        while let Some(cur) = stack.pop() {
            if !self.has_univ_params(cur) || !seen.insert(cur) {
                continue;
            }
            match self.read_expr(cur) {
                Sort { level, .. } => self.collect_params_aux(level, &mut params),
                Const { levels, .. } => {
                    for level in self.read_levels_slice(levels).iter().copied() {
                        self.collect_params_aux(level, &mut params);
                    }
                }
                Local { .. } | LetLocal { .. } => panic!(),
                StringLit { .. } | NatLit { .. } | Var { .. } => {}
                App { fun, arg, .. } => {
                    stack.push(arg);
                    stack.push(fun);
                }
                Pi { binder_type, body, .. } | Lambda { binder_type, body, .. } => {
                    stack.push(body);
                    stack.push(binder_type);
                }
                Let { binder_type, val, body, .. } => {
                    stack.push(body);
                    stack.push(val);
                    stack.push(binder_type);
                }
                Proj { structure, .. } => stack.push(structure),
            }
        }
        params
    }

    /// Lean's `cheap_beta_reduce` (`instantiate.cpp`): when the head of an application is a
    /// lambda whose body, after the arguments it binds are dropped, has no loose bound
    /// variables or is one of those arguments, apply it without an instantiation pass;
    /// otherwise leave `e` as it is. `infer_lambda` and `infer_let` run it on the inferred
    /// type so that a dead binder's variable does not survive in the result.
    pub(crate) fn cheap_beta_reduce(&mut self, e: ExprPtr<'t>) -> ExprPtr<'t> {
        if !matches!(self.read_expr(e), App { .. }) {
            return e;
        }
        let (mut fun, args) = self.unfold_apps(e);
        if !matches!(self.read_expr(fun), Lambda { .. }) {
            return e;
        }
        let args = args.as_slice();
        let mut i = 0usize;
        while let Lambda { body, .. } = self.read_expr(fun) {
            if i >= args.len() {
                break;
            }
            i += 1;
            fun = body;
        }
        if self.num_loose_bvars(fun) == 0 {
            self.foldl_apps(fun, args[i..].iter().copied())
        } else if let Var { dbj_idx } = self.read_expr(fun) {
            let dbj_idx = dbj_idx as usize;
            debug_assert!(dbj_idx < i);
            self.foldl_apps(args[i - dbj_idx - 1], args[i..].iter().copied())
        } else {
            e
        }
    }
}

impl<'t> Expr<'t> {
    /// The number of "loose" bound variables, which is the number of bound variables
    /// in an expression which are boudn by something above it.
    pub(crate) fn num_loose_bvars(&self) -> u16 {
        match self {
            Sort { .. } | Const { .. } | Local { .. } | LetLocal { .. } | StringLit { .. } | NatLit { .. } => 0,
            Var { dbj_idx, .. } => dbj_idx + 1,
            App { num_loose_bvars, .. }
            | Pi { num_loose_bvars, .. }
            | Lambda { num_loose_bvars, .. }
            | Let { num_loose_bvars, .. }
            | Proj { num_loose_bvars, .. } => *num_loose_bvars,
        }
    }

    pub(crate) fn has_fvars(&self) -> bool {
        match self {
            Local { .. } | LetLocal { .. } => true,
            Var { .. } | Sort { .. } | Const { .. } | NatLit { .. } | StringLit { .. } => false,
            App { has_fvars, .. }
            | Pi { has_fvars, .. }
            | Lambda { has_fvars, .. }
            | Proj { has_fvars, .. } => *has_fvars,
            Let { flags, .. } => flags.has_fvars(),
        }
    }

    pub(crate) fn has_univ_params(&self) -> bool {
        match self {
            Var { .. } | NatLit { .. } | StringLit { .. } => false,
            Sort { has_univ_params, .. }
            | Const { has_univ_params, .. }
            | App { has_univ_params, .. }
            | Pi { has_univ_params, .. }
            | Lambda { has_univ_params, .. }
            | Proj { has_univ_params, .. }
            | Local { has_univ_params, .. }
            | LetLocal { has_univ_params, .. } => *has_univ_params,
            Let { flags, .. } => flags.has_univ_params(),
        }
    }
}

/// Stack-inline buffer for `unfold_apps`: holds up to 8 `ExprPtr`s inline without heap allocation,
/// spilling to `Vec` only for >8-argument spines.
#[derive(Debug, Clone)]
pub enum AppArgs<'t> {
    Inline { buf: [ExprPtr<'t>; 8], len: u8 },
    Heap(Vec<ExprPtr<'t>>),
}

impl<'t> AppArgs<'t> {
    #[inline]
    pub fn new() -> Self {
        let dummy = crate::util::Ptr::from(crate::util::DagMarker::ExportFile, 0);
        Self::Inline { buf: [dummy; 8], len: 0 }
    }

    #[inline]
    pub fn as_slice(&self) -> &[ExprPtr<'t>] {
        match self {
            Self::Inline { buf, len } => &buf[..*len as usize],
            Self::Heap(v) => v.as_slice(),
        }
    }

    #[inline]
    pub fn push(&mut self, x: ExprPtr<'t>) {
        match self {
            Self::Inline { buf, len } => {
                let l = *len as usize;
                if l < 8 {
                    buf[l] = x;
                    *len += 1;
                } else {
                    let mut v = Vec::with_capacity(16);
                    v.extend_from_slice(buf);
                    v.push(x);
                    *self = Self::Heap(v);
                }
            }
            Self::Heap(v) => v.push(x),
        }
    }

    #[inline]
    pub fn pop(&mut self) -> Option<ExprPtr<'t>> {
        match self {
            Self::Inline { buf, len } => {
                if *len == 0 {
                    None
                } else {
                    *len -= 1;
                    Some(buf[*len as usize])
                }
            }
            Self::Heap(v) => v.pop(),
        }
    }

    #[inline]
    pub fn reverse(&mut self) {
        match self {
            Self::Inline { buf, len } => buf[..*len as usize].reverse(),
            Self::Heap(v) => v.reverse(),
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        match self {
            Self::Inline { len, .. } => *len = 0,
            Self::Heap(v) => {
                if v.capacity() > 1024 {
                    let dummy = crate::util::Ptr::from(crate::util::DagMarker::ExportFile, 0);
                    *self = Self::Inline { buf: [dummy; 8], len: 0 };
                } else {
                    v.clear();
                }
            }
        }
    }
}

/// Stack-inline buffer of up to 8 `LevelPtr`s (for `InferPiState::universes`), spilling to `Vec`
/// only for telescopes deeper than 8 binders.
#[derive(Debug, Clone)]
pub enum InlineLevels<'t> {
    Inline { buf: [LevelPtr<'t>; 8], len: u8 },
    Heap(Vec<LevelPtr<'t>>),
}

impl<'t> InlineLevels<'t> {
    #[inline]
    pub fn new() -> Self {
        let dummy = crate::util::Ptr::from(crate::util::DagMarker::ExportFile, 0);
        Self::Inline { buf: [dummy; 8], len: 0 }
    }

    #[inline]
    pub fn push(&mut self, x: LevelPtr<'t>) {
        match self {
            Self::Inline { buf, len } => {
                let l = *len as usize;
                if l < 8 {
                    buf[l] = x;
                    *len += 1;
                } else {
                    let mut v = Vec::with_capacity(16);
                    v.extend_from_slice(buf);
                    v.push(x);
                    *self = Self::Heap(v);
                }
            }
            Self::Heap(v) => v.push(x),
        }
    }

    #[inline]
    pub fn pop(&mut self) -> Option<LevelPtr<'t>> {
        match self {
            Self::Inline { buf, len } => {
                if *len == 0 {
                    None
                } else {
                    *len -= 1;
                    Some(buf[*len as usize])
                }
            }
            Self::Heap(v) => v.pop(),
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        match self {
            Self::Inline { len, .. } => *len = 0,
            Self::Heap(v) => {
                if v.capacity() > 1024 {
                    let dummy = crate::util::Ptr::from(crate::util::DagMarker::ExportFile, 0);
                    *self = Self::Inline { buf: [dummy; 8], len: 0 };
                } else {
                    v.clear();
                }
            }
        }
    }
}

impl<'t> std::ops::Deref for AppArgs<'t> {
    type Target = [ExprPtr<'t>];
    #[inline]
    fn deref(&self) -> &[ExprPtr<'t>] {
        self.as_slice()
    }
}

pub enum AppArgsIter<'t> {
    Inline { buf: [ExprPtr<'t>; 8], start: u8, end: u8 },
    Heap(std::vec::IntoIter<ExprPtr<'t>>),
}

impl<'t> Iterator for AppArgsIter<'t> {
    type Item = ExprPtr<'t>;
    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Inline { buf, start, end } => {
                if *start < *end {
                    let x = buf[*start as usize];
                    *start += 1;
                    Some(x)
                } else {
                    None
                }
            }
            Self::Heap(it) => it.next(),
        }
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.len();
        (n, Some(n))
    }
}

impl<'t> DoubleEndedIterator for AppArgsIter<'t> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        match self {
            Self::Inline { buf, start, end } => {
                if *start < *end {
                    *end -= 1;
                    Some(buf[*end as usize])
                } else {
                    None
                }
            }
            Self::Heap(it) => it.next_back(),
        }
    }
}

impl<'t> ExactSizeIterator for AppArgsIter<'t> {
    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::Inline { start, end, .. } => (*end - *start) as usize,
            Self::Heap(it) => it.len(),
        }
    }
}

impl<'t> IntoIterator for AppArgs<'t> {
    type Item = ExprPtr<'t>;
    type IntoIter = AppArgsIter<'t>;
    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        match self {
            Self::Inline { buf, len } => AppArgsIter::Inline { buf, start: 0, end: len },
            Self::Heap(v) => AppArgsIter::Heap(v.into_iter()),
        }
    }
}

