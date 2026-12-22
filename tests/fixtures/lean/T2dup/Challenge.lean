namespace Bar

/-- Public definition used in the statement. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_reverse (xs : List Nat) : sumList xs.reverse = sumList xs := by
  sorry

end Bar
