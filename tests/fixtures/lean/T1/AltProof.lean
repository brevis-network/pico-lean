namespace Foo

-- Positive: different binder names and a different proof; same statement.
theorem my_add_comm (x y : Nat) : x + y = y + x := Nat.add_comm x y

end Foo
