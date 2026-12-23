/-!
Proofs that Lean v4.36.0 accepts, each written to exercise one feature of a kernel checker.
`tests/run_features.sh` dry-runs every theorem with each `--checker` and records which guest
accepts it. Everything here except the theorems named in `Challenge.lean` is private.
-/
namespace Features

/-! A proof that reduces only if a private theorem's proof is unfolded. -/
inductive Reach : Nat → Prop where
  | intro (n : Nat) (h : ∀ m, m < n → Reach m) : Reach n

theorem reach_zero : Reach 0 := Reach.intro 0 (fun _ h => absurd h (Nat.not_lt_zero _))

noncomputable def depth (n : Nat) (r : Reach n) : Nat :=
  Reach.rec (motive := fun _ _ => Nat) (fun n _ _ => n + 7) r

theorem depth_zero : depth 0 reach_zero = 7 := by decide +kernel

theorem unfold_private_theorem : (7 : Nat) = 7 := depth_zero.symm.trans depth_zero

/-! A `have` proved by `rfl` and used at another term. -/
theorem have_rfl_small : ∀ a : Nat, id (Nat.succ a) = Nat.succ a := fun _ =>
  have h : ∀ x : Nat, id x = x := fun _ => rfl
  h _

theorem have_rfl_big : ∀ a : Nat,
    id (Nat.pred (Nat.add a 1000000000)) = Nat.pred (Nat.add a 1000000000) := fun _ =>
  have h : ∀ x : Nat, id x = x := fun _ => rfl
  h _

/-! A `have` whose declared type differs from its value's type by structure eta. -/
theorem have_eta : ∀ (P : Prop) (c d : PLift P) (q : PLift P → Nat), q c = 0 → q d = 0 :=
  fun _ c _ q hc =>
  have e : q (PLift.up c.down) = 0 := hc
  e

/-! Literals. -/
theorem string_literal : "ab" ++ "c" = "abc" := by decide
theorem string_length : "hello, world".length = 12 := by decide
theorem nat_literals : 2 ^ 64 % 1000000007 = 582344008 := by decide
theorem nat_gcd : Nat.gcd 123456789012345678901234567890 987654321098765432109876543210 = 9000000000900000000090 := by decide

/-! A private structure: projections and eta. -/
structure Pair where
  fst : Nat
  snd : Nat

def Pair.sum (p : Pair) : Nat := p.fst + p.snd
theorem Pair.eta (p : Pair) : Pair.mk p.fst p.snd = p := rfl
theorem Pair.sum_mk (a b : Nat) : (Pair.mk a b).sum = a + b := rfl
theorem private_structure : ∀ a b : Nat, a + b = a + b := fun a b =>
  (Pair.sum_mk a b).symm.trans (congrArg Pair.sum (Pair.eta ⟨a, b⟩) ▸ Pair.sum_mk a b)

/-! A private inductive family with an index. -/
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

def Vec.len : Vec α n → Nat
  | .nil => 0
  | .cons _ v => v.len + 1

def Vec.replicate (a : α) : (n : Nat) → Vec α n
  | 0 => .nil
  | n + 1 => .cons a (Vec.replicate a n)

theorem Vec.len_eq : (v : Vec α n) → v.len = n
  | .nil => rfl
  | .cons _ v => congrArg (· + 1) (Vec.len_eq v)

theorem private_family : ∀ n : Nat, ∃ m : Nat, m = n := fun n =>
  ⟨(Vec.replicate () n).len, Vec.len_eq _⟩

/-! Private mutual inductive predicates. -/
mutual
  inductive Even : Nat → Prop where
    | zero : Even 0
    | succ : Odd n → Even (n + 1)
  inductive Odd : Nat → Prop where
    | succ : Even n → Odd (n + 1)
end

theorem even_or_odd : ∀ n : Nat, Even n ∨ Odd n
  | 0 => .inl .zero
  | n + 1 => match even_or_odd n with
    | .inl h => .inr (.succ h)
    | .inr h => .inl (.succ h)

theorem private_mutual : ∀ n : Nat, n = n := fun n =>
  match even_or_odd n with
  | .inl _ => rfl
  | .inr _ => rfl

/-! A private nested inductive type. -/
inductive Tree where
  | node : List Tree → Tree

def Tree.children : Tree → List Tree
  | .node cs => cs

def threeLeaves : Tree := .node [.node [], .node [], .node []]

theorem threeLeaves_children : threeLeaves.children.length = 3 := rfl

theorem private_nested : (3 : Nat) = 3 := threeLeaves_children.symm.trans threeLeaves_children

/-! Quotients. -/
def Unordered : Type := Quot (fun (p q : Nat × Nat) => p.1 + p.2 = q.1 + q.2)

def Unordered.total : Unordered → Nat := Quot.lift (fun p => p.1 + p.2) (fun _ _ h => h)

theorem Unordered.swap (a b : Nat) : (Quot.mk _ (a, b) : Unordered) = Quot.mk _ (b, a) :=
  Quot.sound (Nat.add_comm a b)

theorem quotient : ∀ a b : Nat, a + b = b + a := fun a b =>
  congrArg Unordered.total (Unordered.swap a b)

/-! A projection out of a single-constructor family with an index. -/
inductive Tagged : Nat → Type where
  | mk (n : Nat) (payload : Nat) : Tagged n

def Tagged.payload' : Tagged n → Nat
  | .mk _ p => p

theorem Tagged.payload_mk (n p : Nat) : (Tagged.mk n p).payload' = p := rfl

theorem proj_family : ∀ n : Nat, n = n := fun n =>
  (Tagged.payload_mk 0 n).symm.trans (Tagged.payload_mk 0 n)

/-! A long list and a deep term. -/
def upTo : Nat → List Nat
  | 0 => []
  | n + 1 => n :: upTo n

theorem upTo_length : (upTo 1000).length = 1000 := by decide +kernel

theorem long_list : (1000 : Nat) = 1000 := upTo_length.symm.trans upTo_length

def nest : Nat → Nat
  | 0 => 0
  | n + 1 => id (nest n)

theorem nest_zero : nest 3000 = 0 := by decide +kernel

theorem deep_term : (0 : Nat) = 0 := nest_zero.symm.trans nest_zero

/-! Universe polymorphism. -/
universe u v
structure Box (α : Sort u) : Sort (max 1 u) where
  val : α

def Box.map {α : Sort u} {β : Sort v} (f : α → β) (b : Box α) : Box β := ⟨f b.val⟩

theorem Box.map_id {α : Sort u} (b : Box α) : Box.map id b = b := rfl

theorem universe_poly : ∀ a : Nat, a = a := fun a =>
  show (Box.map id (Box.mk a)).val = (Box.mk a).val from congrArg Box.val (Box.map_id ⟨a⟩)

/-! A private definition by well-founded recursion, used through its unfolding lemma. -/
def halve (n : Nat) : Nat :=
  if h : n < 2 then 0 else halve (n - 2) + 1
termination_by n
decreasing_by omega

theorem halve_le : ∀ n : Nat, halve n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold halve
    split
    · exact Nat.zero_le _
    · have := ih (n - 2) (by omega)
      omega

theorem wf_private : ∀ n : Nat, n ≤ n := fun n =>
  (fun (_ : halve n ≤ n) => Nat.le_refl n) (halve_le n)

/-! Classical logic and `BitVec`. -/
theorem classical : ∀ p : Prop, p ∨ ¬p := Classical.em

theorem bitvec : (0xff#8 + 1#8 : BitVec 8) = 0#8 := by decide

end Features
