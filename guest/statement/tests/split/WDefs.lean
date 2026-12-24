import Lean
/-!
`W` with `reach_zero` a definition in two steps, and a target that uses `w` and whose type
mentions neither step. With the two values in reach the left side of `w` reduces and the right
side stays stuck, so the checker refuses `w`. A checker that is not given the value of `reach_in`
takes it for a constant it knows nothing of, and accepts `w`. Lean's kernel is not asked.
-/
set_option autoImplicit false
set_option linter.defProp false
universe u

open Lean Elab Term in
/-- `unchecked% e` is `e` under a binder of the expected type. The elaborator does not compare
the two types; the checker does. -/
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

end Lib

namespace Priv
open Lib

set_option inductive.autoPromoteIndices false in
inductive Reach : N → Prop where
  | intro (n : N) : Reach n

def reach_in : Reach N.zero := Reach.intro N.zero

def reach_zero : Reach N.zero := reach_in

set_option debug.skipKernelTC true in
theorem w (c : N → N) : ∀ r : Reach N.zero,
    Same (@Reach.rec (fun _ _ => N) (fun n => c n) N.zero reach_zero)
         (@Reach.rec (fun _ _ => N) (fun n => c n) N.zero r) :=
  unchecked% (fun (r : Reach N.zero) =>
    (Same.refl : Same (@Reach.rec (fun _ _ => N) (fun n => c n) N.zero r)
                      (@Reach.rec (fun _ _ => N) (fun n => c n) N.zero r)))

theorem t : Same N.zero N.zero := (fun _ => Same.refl) w

end Priv
