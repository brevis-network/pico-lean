namespace Foo

-- Binder info differs from the Challenge (implicit instead of explicit).
theorem my_add_comm {a b : Nat} : a + b = b + a := Nat.add_comm a b

end Foo
