namespace Foo

-- Base for the hand-crafted `unsafeCast` export: exported together with `unsafeCast`, `True`,
-- `True.intro`, then the target's value is rewritten to `@unsafeCast True _ True.intro`.
theorem my_add_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b

end Foo
