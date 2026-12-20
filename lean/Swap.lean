import Std

/-!
Section 2, equation (1). Work before division by the permanent. A term
(a,b,w) represents the unordered pair of remaining columns a,b and the
weight w from the other rows. Each orientation is included exactly once.
The list need not be complete for the identity to hold.
-/
namespace Minc.Swap

variable {ι : Type} [DecidableEq ι]

abbrev Row (ι : Type) := ι → Nat

def unitRow (i : ι) : Row ι := fun c => if c = i then 1 else 0

def plus (x y : Row ι) : Row ι := fun c => x c + y c

def form : List (ι × ι × Nat) → Row ι → Row ι → Nat
  | [], _, _ => 0
  | (a,b,w) :: ts, x, y =>
      (if a = b then 0 else w * (x a * y b + x b * y a)) + form ts x y

variable (ts : List (ι × ι × Nat))

theorem add_left (x y z : Row ι) :
    form ts (plus x y) z = form ts x z + form ts y z := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨a,b,w⟩
    by_cases h : a = b <;>
      simp only [form, h, if_true, if_false, plus, Nat.add_mul, Nat.mul_add, ih] <;> omega

theorem add_right (x y z : Row ι) :
    form ts x (plus y z) = form ts x y + form ts x z := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨a,b,w⟩
    by_cases h : a = b <;>
      simp only [form, h, if_true, if_false, plus, Nat.mul_add, ih] <;> omega

theorem zero_diag (i : ι) : form ts (unitRow i) (unitRow i) = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨a,b,w⟩
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp [form, ih]
      · simp [form, ih, unitRow, hb]
    · simp [form, ih, unitRow, ha]

theorem symmetric (x y : Row ι) : form ts x y = form ts y x := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨a,b,w⟩
    simp only [form, ih, Nat.mul_comm (x a) (y b), Nat.mul_comm (x b) (y a),
      Nat.add_comm (y b * x a) (y a * x b)]

/-- Removing one copy from a positive coordinate is exact. -/
theorem split_row (u : Row ι) (i : ι) (h : 0 < u i) :
    ∃ x, u = plus x (unitRow i) := by
  refine ⟨fun c => u c - unitRow i c, ?_⟩
  funext c
  by_cases hc : c = i
  · subst c
    simp [plus, unitRow]
    omega
  · simp [plus, unitRow, hc]

/-- The old rows are x+eᵢ and y+eⱼ. Cross addition makes subtraction
exact over Nat. The +2H term is on the side of the OLD permanent. -/
theorem identity_swap (x y : Row ι) (i j : ι) :
    form ts (plus x (unitRow j)) (plus y (unitRow i)) +
      form ts (unitRow i) (plus y (unitRow j)) +
      form ts (plus x (unitRow i)) (unitRow j) =
    form ts (plus x (unitRow i)) (plus y (unitRow j)) +
      form ts (unitRow j) (plus y (unitRow j)) +
      form ts (plus x (unitRow i)) (unitRow i) +
      2 * form ts (unitRow i) (unitRow j) := by
  simp only [add_left, add_right, zero_diag]
  have hs := symmetric ts (unitRow j) (unitRow i)
  omega

/-- Equation (1) multiplied by P. The only assumption on minimality
is the comparison with this one feasible swap. -/
theorem single_swap (x y : Row ι) (i j : ι) (k : Nat)
    (hmin : form ts (plus x (unitRow i)) (plus y (unitRow j)) ≤
      form ts (plus x (unitRow j)) (plus y (unitRow i))) :
    k * form ts (unitRow i) (plus y (unitRow j)) +
      k * form ts (plus x (unitRow i)) (unitRow j) ≤
    k * form ts (unitRow j) (plus y (unitRow j)) +
      k * form ts (plus x (unitRow i)) (unitRow i) +
      2 * k * form ts (unitRow i) (unitRow j) := by
  have h := identity_swap ts x y i j
  rw [Nat.mul_comm 2 k, Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  omega


/-- The sum of the two entries in each column is preserved. -/
theorem column_total (x y : Row ι) (i j c : ι) :
    plus x (unitRow i) c + plus y (unitRow j) c =
    plus x (unitRow j) c + plus y (unitRow i) c := by
  unfold plus
  omega

def total (cs : List ι) (x : Row ι) : Nat := (cs.map x).sum

theorem unit_total (cs : List ι) (x : Row ι) (i : ι) :
    total cs (plus x (unitRow i)) = total cs x + cs.count i := by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    change plus x (unitRow i) c + total cs (plus x (unitRow i)) =
      x c + total cs x + (c :: cs).count i
    by_cases hc : c = i
    · subst c
      simp [ih, plus, unitRow]
      omega
    · simp [ih, plus, unitRow, hc, Nat.add_assoc]

/-- If both columns occur once in the row sum, exchanging them preserves it. -/
theorem row_total (cs : List ι) (x : Row ι) (i j : ι)
    (hi : cs.count i = 1) (hj : cs.count j = 1) :
    total cs (plus x (unitRow i)) = total cs (plus x (unitRow j)) := by
  rw [unit_total, unit_total, hi, hj]

/-- From minimality among all replacements preserving the margins, derive
(1) at every pair of occupied entries, with the denominator cleared. -/
theorem necessary (cs : List ι) (u s : Row ι) (i j : ι) (k : Nat)
    (hi : cs.count i = 1) (hj : cs.count j = 1)
    (hui : 0 < u i) (hsj : 0 < s j)
    (hmin : ∀ v t : Row ι, total cs u = total cs v → total cs s = total cs t →
      (∀ c, u c + s c = v c + t c) → form ts u s ≤ form ts v t) :
    k * form ts (unitRow i) s + k * form ts u (unitRow j) ≤
    k * form ts (unitRow j) s + k * form ts u (unitRow i) +
      2 * k * form ts (unitRow i) (unitRow j) := by
  obtain ⟨x, rfl⟩ := split_row u i hui
  obtain ⟨y, rfl⟩ := split_row s j hsj
  apply single_swap
  exact hmin _ _ (row_total cs x i j hi hj) (row_total cs y j i hj hi)
    (column_total x y i j)

end Minc.Swap
