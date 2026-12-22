namespace Foo

-- A private inductive used by the proof (positive), and the base for the ctor-renaming attack.
private inductive Tok where
  | a
  | b

private theorem tok_ne : Tok.a ≠ Tok.b := fun h => Tok.noConfusion h

theorem my_add_comm (a b : Nat) : a + b = b + a := by
  have _ := tok_ne
  exact Nat.add_comm a b

end Foo
