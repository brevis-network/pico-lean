namespace Foo

private theorem helper (a b : Nat) : a + b + 0 = b + a := by omega

theorem my_add_comm (a b : Nat) : a + b + 0 = b + a := helper a b

end Foo
