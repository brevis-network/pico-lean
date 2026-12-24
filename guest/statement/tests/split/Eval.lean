/-! Kernel evaluation: closed terms the checker reduces to numerals of `N` and compares. Nearly
all of the check is reduction, and next to nothing of it is loading the export. -/

set_option maxRecDepth 100000

namespace Priv

inductive N : Type where
  | zero : N
  | succ : N → N

inductive Same {α : Type} (a : α) : α → Prop where
  | refl : Same a a

noncomputable def add (a b : N) : N :=
  N.rec (motive := fun _ => N) a (fun _ sum => N.succ sum) b

noncomputable def mul (a b : N) : N :=
  N.rec (motive := fun _ => N) N.zero (fun _ product => add product a) b

noncomputable def three : N := N.succ (N.succ (N.succ N.zero))
noncomputable def nine : N := mul three three
noncomputable def thirty : N := add three (mul nine three)

theorem commutes : Same (mul thirty nine) (mul nine thirty) := Same.refl

theorem distributes : Same (mul nine (add nine thirty)) (add (mul nine nine) (mul nine thirty)) :=
  Same.refl

inductive Both (p q : Prop) : Prop where
  | intro : p → q → Both p q

theorem target :
    Both (Same (mul thirty nine) (mul nine thirty))
      (Same (add (mul thirty nine) nine) (add nine (mul nine thirty))) :=
  let _ := distributes
  Both.intro commutes Same.refl

end Priv
