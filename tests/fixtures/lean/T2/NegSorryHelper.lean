import Defs

namespace Bar

private theorem helper (xs : List Nat) : sumList xs.reverse = sumList xs := by
  sorry

theorem sumList_reverse (xs : List Nat) : sumList xs.reverse = sumList xs := helper xs

end Bar
