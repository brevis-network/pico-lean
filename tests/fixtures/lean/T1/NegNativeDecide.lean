namespace Foo

private theorem helper : (2 : Nat) + 2 = 4 := by native_decide

theorem my_add_comm (a b : Nat) : a + b = b + a := by
  have _ := helper
  omega

end Foo
