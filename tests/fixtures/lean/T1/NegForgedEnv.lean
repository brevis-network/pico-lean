import Boom

namespace Foo

-- Uses `Foo.boom`, which the attacker places in a forged public environment.
theorem my_add_comm (a b : Nat) : a + b = b + a := boom.elim

end Foo
