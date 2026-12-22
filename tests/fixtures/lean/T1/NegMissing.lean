namespace Foo

-- The target name is absent: the theorem is called `my_add_comm'`.
theorem my_add_comm' (a b : Nat) : a + b = b + a := Nat.add_comm a b

end Foo
