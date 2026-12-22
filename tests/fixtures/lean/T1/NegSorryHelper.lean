namespace Foo

private theorem helper (a b : Nat) : a + b = b + a := by
  sorry

theorem my_add_comm (a b : Nat) : a + b = b + a := helper a b

end Foo
