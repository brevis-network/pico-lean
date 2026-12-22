namespace Bar

/-- Public definition used in the statement. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

private theorem sumList_append (xs ys : List Nat) :
    sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih]; omega

private theorem small_fact : (List.range 6).length = 6 := by decide

theorem sumList_reverse (xs : List Nat) : sumList xs.reverse = sumList xs := by
  have _ := small_fact
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, sumList_append, ih]
    simp [sumList]
    omega

end Bar
