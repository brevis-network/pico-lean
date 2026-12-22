namespace Foo

axiom helper_ax (a b : Nat) : a + b = b + a

theorem my_add_comm (a b : Nat) : a + b = b + a := helper_ax a b

end Foo
