namespace Foo

-- Target declared as an opaque constant instead of a theorem.
opaque my_add_comm : ∀ (a b : Nat), a + b = b + a := fun a b => Nat.add_comm a b

end Foo
