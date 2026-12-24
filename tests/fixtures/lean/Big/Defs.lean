namespace Big

/-- `n` steps of structural recursion, then `true`. -/
def spin : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, acc => spin n (acc + n)

end Big
