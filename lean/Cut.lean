import Std

/-!
Section 4, equation (3). We work over ℕ, putting the two terms of
the difference on opposite sides and clearing the common denominator.
Throughout, S and T list the two parts of the cut, in any order.
-/
namespace Minc.Cut

variable {ι κ : Type}

def total (xs : List ι) (f : ι → Nat) : Nat := (xs.map f).sum

private theorem total_add (xs : List ι) (f g : ι → Nat) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

private theorem total_mul (xs : List ι) (f : ι → Nat) (a : Nat) :
    total xs (fun i => f i * a) = total xs f * a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.add_mul] at *
    rw [ih]

private theorem exchange (xs : List ι) (ys : List κ) (f : ι → κ → Nat) :
    total xs (fun i => total ys (f i)) =
    total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [total] using ih
  | cons x xs ih =>
    change total ys (f x) + total xs (fun i => total ys (f i)) =
      total ys (fun j => f x j + total xs (fun i => f i j))
    rw [total_add, ih]

private theorem product_sum (R : List ι) (C : List κ) (A : ι → κ → Nat)
    (b : κ → Nat) (k : Nat) (columns : ∀ j, total R (fun w => A w j) = k) :
    total R (fun w => total C (fun j => A w j * b j)) = k * total C b := by
  rw [exchange R C (fun w j => A w j * b j)]
  simp only [total_mul, columns]
  simp only [Nat.mul_comm k, total_mul]

private theorem divide (S T : List ι) (F : ι → ι → Nat)
    (balanced : ∀ v, total (S ++ T) (F v) = total (S ++ T) (fun w => F w v)) :
    total S (fun v => total T (F v)) =
    total S (fun v => total T (fun w => F w v)) := by
  have h := congrArg (total S) (funext balanced)
  have append (f : ι → Nat) : total (S ++ T) f = total S f + total T f := by
    clear h balanced
    induction S with
    | nil => simp [total]
    | cons x xs ih => simp [total, Nat.add_assoc] at *; exact ih
  simp only [append, total_add] at h
  rw [exchange S S F] at h
  exact Nat.add_left_cancel h

/-- The unnormalized weight W can be A times the corresponding first minor.
Thus its row and column sum d is the permanent. -/
theorem conservation (S T : List ι) (C : List κ) (A W : ι → κ → Nat) (k d : Nat)
    (ar : ∀ v, total C (A v) = k)
    (ac : ∀ j, total (S ++ T) (fun w => A w j) = k)
    (wr : ∀ v, total C (W v) = d)
    (wc : ∀ j, total (S ++ T) (fun w => W w j) = d) :
    total S (fun v => total T (fun w => total C (fun j => A w j * W v j))) =
    total S (fun v => total T (fun w => total C (fun j => A v j * W w j))) := by
  apply divide S T (fun v w => total C (fun j => A w j * W v j))
  intro v
  rw [product_sum _ _ A (W v) k ac, wr, Nat.mul_comm k]
  have h := product_sum (S ++ T) C W (A v) d wc
  rw [ar] at h
  simpa only [Nat.mul_comm] using h.symm

/-- Equation (3), with p denoting the numerator in a common scale.
For the paper, p v j = k * per(A(v|j)), and d = k * per(A). -/
theorem equation3 (S T : List ι) (C : List κ) (A p : ι → κ → Nat) (k d : Nat)
    (ar : ∀ v, total C (A v) = k)
    (ac : ∀ j, total (S ++ T) (fun w => A w j) = k)
    (wr : ∀ v, total C (fun j => A v j * p v j) = d)
    (wc : ∀ j, total (S ++ T) (fun w => A w j * p w j) = d) :
    total S (fun v => total T (fun w => total C (fun j => A v j * A w j * p v j))) =
    total S (fun v => total T (fun w => total C (fun j => A v j * A w j * p w j))) := by
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    conservation S T C A (fun v j => A v j * p v j) k d ar ac wr wc

end Minc.Cut
