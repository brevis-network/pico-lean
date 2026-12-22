namespace Bar

/-- Public definition used in the statement; imported by the Challenge and every solution. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

end Bar
