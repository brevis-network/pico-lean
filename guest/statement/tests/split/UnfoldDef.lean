import Lean
/-!
The proof of `Unfold` with `reach_zero` stated as a definition: `depth N.zero reach_zero` reduces
to `one` through the constructor inside `reach_zero`, whose value a definition keeps visible.
-/
set_option autoImplicit false
universe u

open Lean Elab Term in
/-- `unchecked% e` is `e` under a binder of the expected type. The elaborator does not compare
the two types (it does not unfold theorems, so it could not); the kernel does. -/
elab "unchecked% " e:term : term <= expected => do
  let v ← elabTerm e none
  synthesizeSyntheticMVarsNoPostponing
  return mkApp (mkLambda `h .default expected (mkBVar 0)) (← instantiateMVars v)

namespace Lib

inductive N : Type where
  | zero : N
  | succ : N → N

inductive Same {α : Sort u} (a : α) : α → Prop where
  | refl : Same a a

theorem Same.symm {α : Sort u} {a b : α} (h : Same a b) : Same b a :=
  @Same.rec α a (fun x _ => Same x a) Same.refl b h

theorem Same.trans {α : Sort u} {a b c : α} (h₁ : Same a b) (h₂ : Same b c) : Same a c :=
  @Same.rec α b (fun x _ => Same a x) h₁ c h₂

def one : N := N.succ N.zero

def two : N := N.succ one

end Lib

namespace Priv
open Lib

set_option inductive.autoPromoteIndices false in
inductive Reach : N → Prop where
  | intro (n : N) : Reach n

def reach_zero : Reach N.zero := Reach.intro N.zero

noncomputable def depth (n : N) (r : Reach n) : N :=
  @Reach.rec (fun _ _ => N) (fun n => N.succ n) n r

theorem depth_zero : Same (depth N.zero reach_zero) one := unchecked% (Same.refl : Same one one)

theorem target : Same one one := Same.trans (Same.symm depth_zero) depth_zero

end Priv
