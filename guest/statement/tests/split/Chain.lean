/-!
The stand-in public environment (`Lib`) and a private proof (`Priv`) that uses nothing of Lean's
own library, so that the export of `Priv.target` holds these declarations and no others.
-/
set_option autoImplicit false
universe u

namespace Lib

inductive N : Type where
  | zero : N
  | succ : N → N

inductive Same {α : Sort u} (a : α) : α → Prop where
  | refl : Same a a

inductive Absurd : Prop

theorem Same.symm {α : Sort u} {a b : α} (h : Same a b) : Same b a :=
  @Same.rec α a (fun x _ => Same x a) Same.refl b h

theorem Same.trans {α : Sort u} {a b c : α} (h₁ : Same a b) (h₂ : Same b c) : Same a c :=
  @Same.rec α b (fun x _ => Same a x) h₁ c h₂

theorem Absurd.elim {C : Prop} (h : Absurd) : C := @Absurd.rec (fun _ => C) h

noncomputable def N.add (a b : N) : N := @N.rec (fun _ => N) a (fun _ ih => N.succ ih) b

def one : N := N.succ N.zero

def two : N := N.succ one

end Lib

/-! The private proof: definitions, theorems, a structure, a container with a type nested in it,
a mutual block, an opaque constant, a definition with an abstracted proof, and the target. -/
namespace Priv
open Lib

noncomputable def double (a : N) : N := N.add a a

theorem add_zero (a : N) : Same (N.add a N.zero) a := Same.refl

theorem double_zero : Same (double N.zero) N.zero := Same.refl

structure Pair where
  fst : N
  snd : N

def Pair.swap (p : Pair) : Pair := Pair.mk p.snd p.fst

theorem Pair.swap_swap (p : Pair) : Same (Pair.swap (Pair.swap p)) p := Same.refl

inductive Box (α : Type) : Type where
  | mk : α → Box α

inductive Rose : Type where
  | node : Box Rose → Rose

mutual
  inductive Ev : N → Prop where
    | zero : Ev N.zero
    | succ {n : N} : Od n → Ev (N.succ n)
  inductive Od : N → Prop where
    | succ {n : N} : Ev n → Od (N.succ n)
end

theorem ev_two : Ev two := Ev.succ (Od.succ Ev.zero)

opaque secret : N := one

structure Pos where
  val : N
  ok : Same (N.add val N.zero) val

noncomputable def posOne : Pos := Pos.mk one (Same.trans (add_zero one) Same.refl)

theorem uses_all (_r : Rose) (p : Pair) : Same (Pair.swap (Pair.swap p)) p :=
  (fun (_ : Ev two) (_ : Same secret secret) (_ : Same posOne.val one) => Pair.swap_swap p)
    ev_two Same.refl Same.refl

theorem target : Same (double one) two :=
  (fun (_ : ∀ (_ : Rose) (p : Pair), Same (Pair.swap (Pair.swap p)) p)
       (_ : Same (double N.zero) N.zero) => Same.refl) uses_all double_zero

end Priv
