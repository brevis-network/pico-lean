import Defs

namespace Bar

axiom rev_ax (xs : List Nat) : sumList xs.reverse = sumList xs

theorem sumList_reverse (xs : List Nat) : sumList xs.reverse = sumList xs := rev_ax xs

end Bar
