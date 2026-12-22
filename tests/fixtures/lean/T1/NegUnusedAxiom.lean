namespace Foo

-- An extra user axiom the target does not use; export it together with the target.
axiom junk : False

private theorem helper (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => simp
  | succ n ih => omega

theorem my_add_comm (a b : Nat) : a + b = b + a := helper a b

end Foo
