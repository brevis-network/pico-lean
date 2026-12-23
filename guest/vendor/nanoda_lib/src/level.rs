//! Implementation of the `Level` type representing universes
use crate::util::{LevelPtr, LevelsPtr, NamePtr, TcCtx, FxHashSet};

pub(crate) const ZERO_HASH: u64 = 283;
pub(crate) const SUCC_HASH: u64 = 541;
pub(crate) const MAX_HASH: u64 = 1091;
pub(crate) const IMAX_HASH: u64 = 1747;
pub(crate) const PARAM_HASH: u64 = 947;
use Level::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Level<'a> {
    Zero,
    Succ(LevelPtr<'a>, u64),
    Max(LevelPtr<'a>, LevelPtr<'a>, u64),
    IMax(LevelPtr<'a>, LevelPtr<'a>, u64),
    Param(NamePtr<'a>, u64),
}

impl<'a> Level<'a> {
    fn get_hash(&self) -> u64 {
        match self {
            Zero => ZERO_HASH,
            Succ(.., hash) | Max(.., hash) | IMax(.., hash) | Param(.., hash) => *hash,
        }
    }
}

impl<'a> std::hash::Hash for Level<'a> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) { state.write_u64(self.get_hash()) }
}

impl<'t, 'p: 't> TcCtx<'t, 'p> {
    pub(crate) fn level_succs(&self, mut l: LevelPtr<'t>) -> (LevelPtr<'t>, usize) {
        let mut num_succs = 0usize;
        while let Succ(pred, ..) = self.read_level(l) {
            l = pred;
            num_succs += 1;
        }
        (l, num_succs)
    }

    fn combining(&mut self, mut l: LevelPtr<'t>, mut r: LevelPtr<'t>) -> LevelPtr<'t> {
        let mut succs = 0usize;
        let mut base = loop {
            match self.read_level_pair(l, r) {
                (Zero, _) => break r,
                (_, Zero) => break l,
                (Succ(l1, ..), Succ(r1, ..)) => {
                    succs += 1;
                    l = l1;
                    r = r1;
                }
                _ => break self.max(l, r),
            }
        };
        for _ in 0..succs {
            base = self.succ(base);
        }
        base
    }

    pub fn simplify(&mut self, ptr: LevelPtr<'t>) -> LevelPtr<'t> {
        if matches!(self.read_level(ptr), Zero | Param(..)) {
            return ptr;
        }
        let mut done = crate::util::new_fx_hash_map();
        let mut stack = vec![(ptr, false)];
        let zero = self.zero();
        while let Some((cur, ready)) = stack.pop() {
            if done.contains_key(&cur) {
                continue;
            }
            match self.read_level(cur) {
                Zero | Param(..) => {
                    done.insert(cur, cur);
                }
                Succ(val, ..) if !ready => {
                    stack.push((cur, true));
                    if !done.contains_key(&val) {
                        stack.push((val, false));
                    }
                }
                Succ(val, ..) => {
                    let v = done[&val];
                    let res = if v == val { cur } else { self.succ(v) };
                    done.insert(cur, res);
                }
                Max(l, r, ..) | IMax(l, r, ..) if !ready => {
                    stack.push((cur, true));
                    if !done.contains_key(&r) {
                        stack.push((r, false));
                    }
                    if !done.contains_key(&l) {
                        stack.push((l, false));
                    }
                }
                Max(l, r, ..) => {
                    let (ls, rs) = (done[&l], done[&r]);
                    let res = self.combining(ls, rs);
                    done.insert(cur, res);
                }
                IMax(l, r, ..) => {
                    let (l_simp, r_simp) = (done[&l], done[&r]);
                    // Both l_simp and r_simp are already simplified, so leq_core can run directly.
                    let l_is_zero = self.leq_core(l_simp, zero, 0);
                    let l_is_one = !l_is_zero
                        && matches!(self.read_level(l_simp), Succ(pred, _) if self.leq_core(pred, zero, 0));
                    let res = if l_is_zero || l_is_one {
                        r_simp
                    } else {
                        match self.read_level(r_simp) {
                            Zero => r_simp,
                            Succ(..) => self.combining(l_simp, r_simp),
                            _ => {
                                if l_simp == l && r_simp == r {
                                    cur
                                } else {
                                    self.imax(l_simp, r_simp)
                                }
                            }
                        }
                    };
                    done.insert(cur, res);
                }
            }
        }
        done[&ptr]
    }

    /// returns `true` iff every element in `ls` is a `Param`, and `ls` has no duplicate elements.
    pub(crate) fn no_dupes_all_params(&mut self, ls: LevelsPtr<'t>) -> bool {
        let mut set = crate::util::new_fx_hash_set();
        for l in self.read_levels(ls).iter().copied() {
            match self.read_level(l) {
                Param(..) =>
                    if set.contains(&l) {
                        return false
                    } else {
                        set.insert(l);
                    },
                _ => return false,
            }
        }
        true
    }

    /// Whether `level` mentions any `Level::Param`.
    pub(crate) fn level_has_param(&self, level: LevelPtr<'t>) -> bool {
        let mut stack = vec![level];
        while let Some(cur) = stack.pop() {
            match self.read_level(cur) {
                Zero => {}
                Param(..) => return true,
                Succ(v, ..) => {
                    let (base, _) = self.level_succs(v);
                    stack.push(base);
                }
                Max(l, r, ..) | IMax(l, r, ..) => {
                    stack.push(r);
                    stack.push(l);
                }
            }
        }
        false
    }

    pub(crate) fn levels_have_param(&self, ls: LevelsPtr<'t>) -> bool {
        let slice = self.read_levels(ls);
        slice.iter().copied().any(|l| self.level_has_param(l))
    }

    /// Return `uparams [ks |-> vs]` for a list of uparams
    pub fn subst_levels(&mut self, uparams: LevelsPtr<'t>, ks: LevelsPtr<'t>, vs: LevelsPtr<'t>) -> LevelsPtr<'t> {
        let cur = self.read_levels(uparams);
        if cur.is_empty() || ks == vs {
            return uparams;
        }
        let mut changed = false;
        let mut out = Vec::with_capacity(cur.len());
        for &l in cur.iter() {
            let nl = self.subst_level(l, ks, vs);
            if nl != l {
                changed = true;
            }
            out.push(nl);
        }
        if !changed {
            uparams
        } else {
            self.alloc_levels(std::sync::Arc::from(out))
        }
    }

    /// Return `uparam [ks |-> vs]`
    pub fn subst_level(&mut self, level: LevelPtr<'t>, ks: LevelsPtr<'t>, vs: LevelsPtr<'t>) -> LevelPtr<'t> {
        if ks == vs {
            return level;
        }
        match self.read_level(level) {
            Zero => return self.zero(),
            Param(..) => {
                let (ks_s, vs_s) = (self.read_levels(ks), self.read_levels(vs));
                for (&k, &v) in ks_s.iter().zip(vs_s.iter()) {
                    if level == k {
                        return v;
                    }
                }
                return level;
            }
            _ => {}
        }
        let (ks_s, vs_s) = (self.read_levels(ks), self.read_levels(vs));
        if ks_s.is_empty() {
            return level;
        }
        let mut done = crate::util::new_fx_hash_map();
        let mut stack = vec![(level, false)];
        while let Some((cur, ready)) = stack.pop() {
            if done.contains_key(&cur) {
                continue;
            }
            match self.read_level(cur) {
                Zero => {
                    done.insert(cur, self.zero());
                }
                Param(..) => {
                    let mut mapped = cur;
                    for (&k, &v) in ks_s.iter().zip(vs_s.iter()) {
                        if cur == k {
                            mapped = v;
                            break;
                        }
                    }
                    done.insert(cur, mapped);
                }
                Succ(val, ..) if !ready => {
                    stack.push((cur, true));
                    if !done.contains_key(&val) {
                        stack.push((val, false));
                    }
                }
                Succ(val, ..) => {
                    let v = done[&val];
                    let res = if v == val { cur } else { self.succ(v) };
                    done.insert(cur, res);
                }
                Max(l, r, ..) | IMax(l, r, ..) if !ready => {
                    stack.push((cur, true));
                    if !done.contains_key(&r) {
                        stack.push((r, false));
                    }
                    if !done.contains_key(&l) {
                        stack.push((l, false));
                    }
                }
                Max(l, r, ..) => {
                    let (lp, rp) = (done[&l], done[&r]);
                    let res = if lp == l && rp == r { cur } else { self.max(lp, rp) };
                    done.insert(cur, res);
                }
                IMax(l, r, ..) => {
                    let (lp, rp) = (done[&l], done[&r]);
                    let res = if lp == l && rp == r { cur } else { self.imax(lp, rp) };
                    done.insert(cur, res);
                }
            }
        }
        done[&level]
    }

    /// for some level `l` and list of params `ps`, assert that:\
    /// `forall Param(n) e. l, n e. params`
    pub(crate) fn all_uparams_defined(&self, level: LevelPtr<'t>, params: LevelsPtr<'t>) -> bool {
        let allowed = self.read_levels(params);
        let mut stack = vec![level];
        while let Some(cur) = stack.pop() {
            match self.read_level(cur) {
                Zero => {}
                Succ(val, ..) => {
                    let (base, _) = self.level_succs(val);
                    stack.push(base);
                }
                Max(l, r, ..) | IMax(l, r, ..) => {
                    stack.push(r);
                    stack.push(l);
                }
                Param(..) => {
                    if !allowed.iter().copied().any(|x| x == cur) {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn is_any_max(&self, level: LevelPtr<'t>) -> bool { matches!(self.read_level(level), Max(..) | IMax(..)) }

    fn is_param(&self, level: LevelPtr<'t>) -> bool { matches!(self.read_level(level), Param(..)) }

    fn subst_simp(&mut self, level: LevelPtr<'t>, ks: LevelsPtr<'t>, vs: LevelsPtr<'t>) -> LevelPtr<'t> {
        let l = self.subst_level(level, ks, vs);
        self.simplify(l)
    }

    fn prepare_imax_cases(
        &mut self,
        param: LevelPtr<'t>,
        lhs: LevelPtr<'t>,
        rhs: LevelPtr<'t>,
    ) -> ((LevelPtr<'t>, LevelPtr<'t>), (LevelPtr<'t>, LevelPtr<'t>)) {
        let zero = self.zero();
        let succ_param = self.succ(param);
        let zero_slice = self.alloc_levels_slice(&[zero]);
        let succ_param_slice = self.alloc_levels_slice(&[succ_param]);
        let param_slice = self.alloc_levels_slice(&[param]);

        let lhs_0 = self.subst_simp(lhs, param_slice, zero_slice);
        let rhs_0 = self.subst_simp(rhs, param_slice, zero_slice);
        let lhs_s = self.subst_simp(lhs, param_slice, succ_param_slice);
        let rhs_s = self.subst_simp(rhs, param_slice, succ_param_slice);
        ((lhs_0, rhs_0), (lhs_s, rhs_s))
    }

    // The more positive `diff` is, the more `Succ`s have been stripped from the right side compared to the left side.
    pub(crate) fn leq_core(&mut self, l_in: LevelPtr<'t>, r_in: LevelPtr<'t>, diff: isize) -> bool {
        enum Task<'a> {
            Eval(LevelPtr<'a>, LevelPtr<'a>, isize),
            AndRight(LevelPtr<'a>, LevelPtr<'a>, isize),
            OrRight(LevelPtr<'a>, LevelPtr<'a>, isize),
        }
        let mut tasks = vec![Task::Eval(l_in, r_in, diff)];
        let mut res = true;
        while let Some(task) = tasks.pop() {
            match task {
                Task::AndRight(l2, r2, d2) => {
                    if res {
                        tasks.push(Task::Eval(l2, r2, d2));
                    }
                }
                Task::OrRight(l2, r2, d2) => {
                    if !res {
                        tasks.push(Task::Eval(l2, r2, d2));
                    }
                }
                Task::Eval(l0, r0, d0) => {
                    let (l, ls) = self.level_succs(l0);
                    let (r, rs) = self.level_succs(r0);
                    let d = d0 - (ls as isize) + (rs as isize);
                    match self.read_level_pair(l, r) {
                        (Zero, _) if d >= 0 => res = true,
                        (_, Zero) if d < 0 => res = false,
                        (Param(a, ..), Param(x, ..)) => res = a == x && d >= 0,
                        (Param(..), Zero) => res = false,
                        (Zero, Param { .. }) => res = d >= 0,
                        (Max(a, b, ..), _) => {
                            tasks.push(Task::AndRight(b, r, d));
                            tasks.push(Task::Eval(a, r, d));
                        }
                        (Param(..), Max(x, y, ..)) | (Zero, Max(x, y, ..)) => {
                            tasks.push(Task::OrRight(l, y, d));
                            tasks.push(Task::Eval(l, x, d));
                        }
                        (IMax(a, b, ..), IMax(x, y, ..)) if (a == x) && (b == y) && d >= 0 => {
                            res = true;
                        }
                        (IMax(_, b, _), _) if self.is_param(b) => {
                            let ((l0c, r0c), (lsc, rsc)) = self.prepare_imax_cases(b, l, r);
                            tasks.push(Task::AndRight(lsc, rsc, d));
                            tasks.push(Task::Eval(l0c, r0c, d));
                        }
                        (_, IMax(_, y, _)) if self.is_param(y) => {
                            let ((l0c, r0c), (lsc, rsc)) = self.prepare_imax_cases(y, l, r);
                            tasks.push(Task::AndRight(lsc, rsc, d));
                            tasks.push(Task::Eval(l0c, r0c, d));
                        }
                        (IMax(a, b, ..), _) if self.is_any_max(b) => match self.read_level(b) {
                            IMax(x, y, ..) => {
                                let new_lhs = self.imax(a, y);
                                let new_rhs = self.imax(x, y);
                                let new_max = self.max(new_lhs, new_rhs);
                                tasks.push(Task::Eval(new_max, r, d));
                            }
                            Max(x, y, ..) => {
                                let new_lhs = self.imax(a, x);
                                let new_rhs = self.imax(a, y);
                                let new_max = self.max(new_lhs, new_rhs);
                                let new_max = self.simplify(new_max);
                                tasks.push(Task::Eval(new_max, r, d));
                            }
                            _ => panic!(),
                        },
                        (_, IMax(x, y, ..)) if self.is_any_max(y) => match self.read_level(y) {
                            IMax(j, k, ..) => {
                                let new_lhs = self.imax(x, k);
                                let new_rhs = self.imax(j, k);
                                let new_max = self.max(new_lhs, new_rhs);
                                tasks.push(Task::Eval(l, new_max, d));
                            }
                            Max(j, k, ..) => {
                                let new_lhs = self.imax(x, j);
                                let new_rhs = self.imax(x, k);
                                let new_rhs = self.max(new_lhs, new_rhs);
                                let new_rhs = self.simplify(new_rhs);
                                tasks.push(Task::Eval(l, new_rhs, d));
                            }
                            _ => panic!(),
                        },
                        _ => panic!(),
                    }
                }
            }
        }
        res
    }

    pub fn leq(&mut self, l: LevelPtr<'t>, r: LevelPtr<'t>) -> bool {
        let l_prime = self.simplify(l);
        let r_prime = self.simplify(r);
        self.leq_core(l_prime, r_prime, 0)
    }

    pub fn eq_antisymm(&mut self, l: LevelPtr<'t>, r: LevelPtr<'t>) -> bool { self.leq(l, r) && self.leq(r, l) }

    pub fn eq_antisymm_many(&mut self, xs: LevelsPtr<'t>, ys: LevelsPtr<'t>) -> bool {
        let xs = self.read_levels(xs).clone();
        let ys = self.read_levels(ys).clone();
        if xs.len() != ys.len() {
            return false
        }
        xs.iter().copied().zip(ys.iter().copied()).all(|(x, y)| self.eq_antisymm(x, y))
    }

    /// Does this list of universe parameters already contain `Param(n)` for some `n : Name`
    ///
    /// Used for generating a unique elim universe in the inductive module
    pub(crate) fn contains_param(&self, uparams: LevelsPtr<'t>, candidate: NamePtr<'t>) -> bool {
        self.read_levels(uparams).iter().copied().any(|lptr| match self.read_level(lptr) {
            Param(n, ..) => n == candidate,
            _ => false,
        })
    }
    
    /// l <= 0 -> is_zero(l)
    pub fn is_zero(&mut self, level: LevelPtr<'t>) -> bool {
        let zero = self.zero();
        self.leq(level, zero)
    }

    // 1 <= level -> is_nonzero(level)
    pub fn is_nonzero(&mut self, level: LevelPtr<'t>) -> bool {
        let zero = self.zero();
        let one = self.succ(zero);
        self.leq(one, level)
    }
    
    pub fn may_be_prop(&self, level: LevelPtr<'t>) -> bool {
        !self.is_never_zero(level)
    }

    pub fn is_never_zero(&self, level: LevelPtr<'t>) -> bool {
        let mut stack = vec![level];
        while let Some(cur) = stack.pop() {
            match self.read_level(cur) {
                Zero | Param(..) => {}
                Succ(..) => return true,
                Max(l, r, ..) => {
                    stack.push(r);
                    stack.push(l);
                }
                IMax(_, r, ..) => stack.push(r),
            }
        }
        false
    }
    
    pub fn collect_params_aux(&self, level: LevelPtr<'t>, params: &mut FxHashSet<LevelPtr<'t>>) {
        let mut stack = vec![level];
        while let Some(cur) = stack.pop() {
            match self.read_level(cur) {
                Zero => {}
                Succ(inner, ..) => {
                    let (base, _) = self.level_succs(inner);
                    stack.push(base);
                }
                Param(..) => {
                    params.insert(cur);
                }
                Max(l, r, ..) | IMax(l, r, ..) => {
                    stack.push(r);
                    stack.push(l);
                }
            }
        }
    }
}

