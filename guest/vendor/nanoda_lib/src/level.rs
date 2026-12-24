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

    #[inline]
    fn is_simple_level(&self, ptr: LevelPtr<'t>) -> bool {
        let (base, _) = self.level_succs(ptr);
        matches!(self.read_level(base), Zero | Param(..))
    }

    fn simplify_imax_of_simplified(
        &mut self,
        cur: LevelPtr<'t>,
        l: LevelPtr<'t>,
        r: LevelPtr<'t>,
        l_simp: LevelPtr<'t>,
        r_simp: LevelPtr<'t>,
    ) -> LevelPtr<'t> {
        let zero = self.zero();
        let l_is_zero = self.leq_core(l_simp, zero, 0);
        let l_is_one = !l_is_zero
            && matches!(self.read_level(l_simp), Succ(pred, _) if self.leq_core(pred, zero, 0));
        if l_is_zero || l_is_one {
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
        }
    }

    pub fn simplify(&mut self, ptr: LevelPtr<'t>) -> LevelPtr<'t> {
        if self.is_simple_level(ptr) {
            return ptr;
        }
        match self.read_level(ptr) {
            Max(l, r, ..) if self.is_simple_level(l) && self.is_simple_level(r) => {
                return self.combining(l, r);
            }
            IMax(l, r, ..) if self.is_simple_level(l) && self.is_simple_level(r) => {
                return self.simplify_imax_of_simplified(ptr, l, r, l, r);
            }
            _ => {}
        }
        let mut done = crate::util::new_fx_hash_map();
        let mut stack = vec![(ptr, false)];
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
                    let res = self.simplify_imax_of_simplified(cur, l, r, l_simp, r_simp);
                    done.insert(cur, res);
                }
            }
        }
        done[&ptr]
    }

    /// returns `true` iff every element in `ls` is a `Param`, and `ls` has no duplicate elements.
    pub(crate) fn no_dupes_all_params(&mut self, ls: LevelsPtr<'t>) -> bool {
        let slice = self.read_levels_slice(ls);
        if slice.len() <= 8 {
            for (i, &l) in slice.iter().enumerate() {
                if !matches!(self.read_level(l), Param(..)) || slice[..i].contains(&l) {
                    return false;
                }
            }
            return true;
        }
        let mut set = crate::util::new_fx_hash_set();
        for &l in slice {
            match self.read_level(l) {
                Param(..) =>
                    if !set.insert(l) {
                        return false
                    },
                _ => return false,
            }
        }
        true
    }

    /// Whether `level` mentions any `Level::Param`.
    pub(crate) fn level_has_param(&self, level: LevelPtr<'t>) -> bool {
        let (base, _) = self.level_succs(level);
        match self.read_level(base) {
            Zero => return false,
            Param(..) => return true,
            _ => {}
        }
        let mut stack = vec![base];
        while let Some(cur) = stack.pop() {
            match self.read_level(cur) {
                Zero => {}
                Param(..) => return true,
                Succ(v, ..) => {
                    let (b, _) = self.level_succs(v);
                    stack.push(b);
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
        self.read_levels_slice(ls)
            .iter()
            .copied()
            .any(|l| self.level_has_param(l))
    }

    /// Return `uparams [ks |-> vs]` for a list of uparams
    pub fn subst_levels(&mut self, uparams: LevelsPtr<'t>, ks: LevelsPtr<'t>, vs: LevelsPtr<'t>) -> LevelsPtr<'t> {
        if ks == vs {
            return uparams;
        }
        let len = self.read_levels_slice(uparams).len();
        if len == 0 {
            return uparams;
        }
        if len <= 8 {
            let dummy = self.zero();
            let mut in_buf = [dummy; 8];
            in_buf[..len].copy_from_slice(self.read_levels_slice(uparams));
            let mut out_buf = [dummy; 8];
            let mut changed = false;
            for i in 0..len {
                let l = in_buf[i];
                let nl = self.subst_level(l, ks, vs);
                if nl != l {
                    changed = true;
                }
                out_buf[i] = nl;
            }
            return if !changed {
                uparams
            } else {
                self.alloc_levels_slice(&out_buf[..len])
            };
        }
        let cur = self.read_levels(uparams);
        let mut changed = false;
        let mut out = Vec::with_capacity(len);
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
            self.alloc_levels_slice(&out)
        }
    }

    /// Return `uparam [ks |-> vs]`
    pub fn subst_level(&mut self, level: LevelPtr<'t>, ks: LevelsPtr<'t>, vs: LevelsPtr<'t>) -> LevelPtr<'t> {
        if ks == vs {
            return level;
        }
        let (base, num_succs) = self.level_succs(level);
        match self.read_level(base) {
            Zero => return if num_succs == 0 { self.zero() } else { level },
            Param(..) => {
                let mut mapped = base;
                for (&k, &v) in self
                    .read_levels_slice(ks)
                    .iter()
                    .zip(self.read_levels_slice(vs).iter())
                {
                    if base == k {
                        mapped = v;
                        break;
                    }
                }
                if mapped == base {
                    return level;
                }
                for _ in 0..num_succs {
                    mapped = self.succ(mapped);
                }
                return mapped;
            }
            _ => {}
        }
        if self.read_levels_slice(ks).is_empty() {
            return level;
        }
        let (ks_s, vs_s) = (self.read_levels(ks), self.read_levels(vs));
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
        let allowed = self.read_levels_slice(params);
        let (base, _) = self.level_succs(level);
        match self.read_level(base) {
            Zero => return true,
            Param(..) => return allowed.contains(&base),
            _ => {}
        }
        let mut stack = vec![base];
        while let Some(cur) = stack.pop() {
            match self.read_level(cur) {
                Zero => {}
                Succ(val, ..) => {
                    let (b, _) = self.level_succs(val);
                    stack.push(b);
                }
                Max(l, r, ..) | IMax(l, r, ..) => {
                    stack.push(r);
                    stack.push(l);
                }
                Param(..) => {
                    if !allowed.contains(&cur) {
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
        if l_in == r_in && diff >= 0 {
            return true;
        }
        let (l_init, ls_init) = self.level_succs(l_in);
        let (r_init, rs_init) = self.level_succs(r_in);
        let d_init = diff - (ls_init as isize) + (rs_init as isize);
        match self.read_level_pair(l_init, r_init) {
            (Zero, _) if d_init >= 0 => return true,
            (_, Zero) if d_init < 0 => return false,
            (Param(a, ..), Param(x, ..)) => return a == x && d_init >= 0,
            (Param(..), Zero) => return false,
            (Zero, Param { .. }) => return d_init >= 0,
            (IMax(a, b, ..), IMax(x, y, ..)) if (a == x) && (b == y) && d_init >= 0 => {
                return true
            }
            _ => {}
        }

        enum Task<'a> {
            Eval(LevelPtr<'a>, LevelPtr<'a>, isize),
            AndRight(LevelPtr<'a>, LevelPtr<'a>, isize),
            OrRight(LevelPtr<'a>, LevelPtr<'a>, isize),
        }
        let mut tasks = vec![Task::Eval(l_init, r_init, d_init)];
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

    pub fn eq_antisymm(&mut self, l: LevelPtr<'t>, r: LevelPtr<'t>) -> bool {
        if l == r {
            return true;
        }
        self.leq(l, r) && self.leq(r, l)
    }

    pub fn eq_antisymm_many(&mut self, xs: LevelsPtr<'t>, ys: LevelsPtr<'t>) -> bool {
        if xs == ys {
            return true;
        }
        let len = {
            let xs_s = self.read_levels_slice(xs);
            let ys_s = self.read_levels_slice(ys);
            if xs_s.len() != ys_s.len() {
                return false;
            }
            xs_s.len()
        };
        if len <= 8 {
            let dummy = self.zero();
            let mut pairs = [(dummy, dummy); 8];
            {
                let xs_s = self.read_levels_slice(xs);
                let ys_s = self.read_levels_slice(ys);
                for i in 0..len {
                    pairs[i] = (xs_s[i], ys_s[i]);
                }
            }
            return pairs[..len].iter().all(|&(x, y)| self.eq_antisymm(x, y));
        }
        let xs = self.read_levels(xs);
        let ys = self.read_levels(ys);
        xs.iter().copied().zip(ys.iter().copied()).all(|(x, y)| self.eq_antisymm(x, y))
    }

    /// Does this list of universe parameters already contain `Param(n)` for some `n : Name`
    ///
    /// Used for generating a unique elim universe in the inductive module
    pub(crate) fn contains_param(&self, uparams: LevelsPtr<'t>, candidate: NamePtr<'t>) -> bool {
        self.read_levels_slice(uparams).iter().copied().any(|lptr| match self.read_level(lptr) {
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
        match self.read_level(level) {
            Zero | Param(..) => return false,
            Succ(..) => return true,
            _ => {}
        }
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
        let (base, _) = self.level_succs(level);
        match self.read_level(base) {
            Zero => return,
            Param(..) => {
                params.insert(base);
                return;
            }
            _ => {}
        }
        let mut stack = vec![base];
        while let Some(cur) = stack.pop() {
            match self.read_level(cur) {
                Zero => {}
                Succ(inner, ..) => {
                    let (b, _) = self.level_succs(inner);
                    stack.push(b);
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

