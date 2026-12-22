namespace Foo

private theorem helper (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => simp
  | succ n ih => omega

theorem my_add_comm (a b : Nat) : a + b = b + a := helper a b

end Foo
