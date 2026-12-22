namespace Foo

-- Target declared as a definition instead of a theorem.
def my_add_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b

end Foo
