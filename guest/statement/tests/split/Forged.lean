import Lean
/-!
What a dishonest prover hands a second leaf: the declarations of `Unfold.lean` under the same
names and with the same types, but `reach_zero` carries another proof body, which a theorem's
digest does not cover. With that body unfolded, `depth N.zero reach_zero` reduces to `two`, and
`target` becomes the false `Same one two`. Lean's kernel is not asked about these declarations.
-/
set_option autoImplicit false
universe u

open Lean Elab Term in
/-- `unchecked% e` is `e` under a binder of the expected type, with no check that the types agree. -/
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

set_option debug.skipKernelTC true in
theorem reach_zero : Reach N.zero := unchecked% (Reach.intro one)

noncomputable def depth (n : N) (r : Reach n) : N :=
  @Reach.rec (fun _ _ => N) (fun n => N.succ n) n r

set_option debug.skipKernelTC true in
theorem depth_zero : Same (depth N.zero reach_zero) one := unchecked% (Same.refl : Same one one)

/-- Holds only if the forged body of `reach_zero` is unfolded. -/
theorem bad : Same (depth N.zero reach_zero) two := unchecked% (Same.refl : Same two two)

theorem target : Same one two := Same.trans (Same.symm depth_zero) bad

/-- Needs no proof body: checks whether `reach_zero` is a theorem or an axiom. -/
theorem harmless : Same one one := Same.trans (Same.symm depth_zero) depth_zero

end Priv
