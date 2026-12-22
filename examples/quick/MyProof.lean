-- The prover's file: the same statement, proved with a private helper lemma.
-- Neither this file nor `symm_aux` leaves the prover's machine.
namespace Quick

private theorem symm_aux {α : Sort u} {x y : α} (h : x = y) : y = x := h ▸ rfl

theorem eq_chain {α : Sort u} (a b c : α) (h₁ : a = b) (h₂ : c = b) : a = c :=
  h₁.trans (symm_aux h₂)

end Quick
