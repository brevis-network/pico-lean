/-!
Fixtures for the kernel's typing of `let`. Lean's `infer_let` opens the binder with a free
variable whose type is the declared type, infers the body under it, and keeps the `let` in the
result only when the body's type mentions the variable. Each declaration here must check; the
tests also look at the shape of the inferred types.
-/
set_option autoImplicit false
universe u

namespace Lib

inductive N : Type where
  | zero : N
  | succ : N → N

inductive Same {α : Sort u} (a : α) : α → Prop where
  | refl : Same a a

structure P where
  fst : N
  snd : N

end Lib

namespace Priv
open Lib

/-- A dead `let`: the body's type is `N`, which does not mention `x`, so the inferred type is
`N` with no `let` around it. -/
def deadLet : N := let x := N.zero; N.succ x

/-- A kept `let`, the shape of `Eq.rec` under `let h := ...`: the motive is a variable, so the
body's type `M b h` mentions `h` and the inferred type is `let h := hab; M b h`. -/
theorem keptLet (a b : N) (hab : Same a b) (M : (b : N) → Same a b → Prop)
    (ma : M a Same.refl) : M b hab :=
  let h := hab; @Same.rec N a M ma b h

/-- A lambda motive whose body is closed: `cheap_beta_reduce` turns the body's type
`(fun _ _ => Q) b h` into `Q`, which does not mention `h`, so the `let` is dropped. -/
theorem letBetaDead (a b : N) (hab : Same a b) (Q : Prop) (q : Q) : Q :=
  let h := hab; @Same.rec N a (fun _ _ => Q) q b h

/-- A lambda motive whose body keeps a bound variable: `cheap_beta_reduce` leaves
`(fun b _ => P b) b h` alone (it never instantiates), so the `let` is kept, as in Lean. -/
theorem letBetaKept (a b : N) (hab : Same a b) (P : N → Prop) (pa : P a) : P b :=
  let h := hab; @Same.rec N a (fun b _ => P b) pa b h

/-- `cheap_beta_reduce` in `infer_lambda`: the body's type `(fun _ _ => Q) b h` becomes `Q`. -/
theorem lamBeta (a b : N) (Q : Prop) (q : Q) : Same a b → Q :=
  fun h => @Same.rec N a (fun _ _ => Q) q b h

/-- The redex `(fun b _ => P b) b h` stays in the inferred type of the lambda. -/
theorem lamBetaKept (a b : N) (P : N → Prop) (pa : P a) : Same a b → P b :=
  fun h => @Same.rec N a (fun b _ => P b) pa b h

/-- Nested dead lets. -/
def nested : N := let x := N.zero; let y := N.succ x; let z := N.succ y; N.succ z

/-- Nested lets kept: the inner value and the body's type mention the outer variable. -/
theorem nestedKept (a : N) : Same (N.succ a) (N.succ a) :=
  let x := a; let y := N.succ x; (Same.refl : Same y y)

/-- A `let` in a `Pi` binder's type and in a lambda binder's type. -/
def letInPi (f : (let T := N; T) → N) : N := f N.zero
def letInLam : N → N := fun (x : let T := N; T) => x
theorem letInBinderReduces : Same (letInPi letInLam) N.zero := Same.refl

/-- A let-local under the kernel's `Nat` literal extension. -/
theorem natLet : (let x := 3; x + 4) = 7 := rfl
theorem natLetVar (n : Nat) : (let x := n; Nat.succ x) = n + 1 := rfl

/-- The value is a β-redex and the body projects out of the variable. -/
def projRedex (p : P) : N := let q : P := (fun (r : P) => r) p; q.fst
theorem projRedexReduces :
    Same (let q : P := (fun (r : P) => r) (P.mk N.zero (N.succ N.zero)); q.snd) (N.succ N.zero) :=
  Same.refl
/-- A projection of a let-local whose result feeds another `let`. -/
def projLet (p : P) : N := let q := p; let r := q.fst; N.succ r

/-- Typing the body reduces the let-local itself: `Nat.succ y` needs `T ≡ Nat`, so `whnf_core`
unfolds the let-local `T` to its value (zeta). The body's type `(y : T) → Nat` mentions `T`, so
the inferred type is `let T := Nat; (y : T) → Nat`. -/
def letTypeWhnf : Nat → Nat := let T : Type := Nat; fun y : T => Nat.succ y
theorem letTypeWhnfReduces : letTypeWhnf 2 = 3 := rfl

/-- A let-local the `Nat` literal extension has to see through: typing `rfl` against
`x + 4 = 7` reduces `x + 4`, which unfolds the let-local `x` to `3`. -/
def natLetWhnf : Nat := let x := 3; (fun (_ : x + 4 = 7) => x) rfl
theorem natLetWhnfReduces : natLetWhnf = 3 := rfl

/-- A value that is itself a `let`, and a body that does not use the variable at all. -/
def letOfLet : Nat := let x := (let y := 1; y + 1); x + x
theorem letOfLetReduces : letOfLet = 4 := rfl
def letUnused : Nat := let x := 1; 2
theorem letUnusedReduces : letUnused = 2 := rfl

end Priv
