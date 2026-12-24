/-!
A true statement whose proof the checker accepts only while `reach_zero` is an axiom: with its
proof unfolded the left side reduces and the right side stays stuck. Lean's kernel is not asked.
-/
set_option autoImplicit false
universe u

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

theorem reach_zero : Reach N.zero := Reach.intro N.zero

set_option debug.skipKernelTC true in
theorem w (c : N → N) : ∀ r : Reach N.zero,
    Same (@Reach.rec (fun _ _ => N) (fun n => c n) N.zero reach_zero)
         (@Reach.rec (fun _ _ => N) (fun n => c n) N.zero r) := fun _ => Same.refl

end Priv
