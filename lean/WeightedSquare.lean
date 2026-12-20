import Average

namespace Minc.Average
variable {ι : Type}

private theorem list_mono (xs : List ι) (f g : ι → Int) (h : ∀ i ∈ xs, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    exact Int.add_le_add (h i (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

private theorem pull_right (xs : List ι) (f : ι → Int) (c : Int) :
    total xs (fun i => f i * c) = total xs f * c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.add_mul] at *
    rw [ih]

theorem product_mean (xs : List ι) (w f g : ι → Int) :
    average xs w (fun i j => f i * g j) =
      total xs (fun i => w i * f i) * total xs (fun i => w i * g i) := by
  unfold average
  rw [← pull_right]
  congr 1
  funext i
  rw [Int.mul_comm _ (total xs _), ← pull_right]
  congr 1
  funext j
  ac_rfl

private theorem pair_square (x y : Int) : x*y + y*x ≤ x*x + y*y := by
  have h : 0 ≤ (x-y)*(x-y) := by
    by_cases hz : 0 ≤ x-y
    · exact Int.mul_nonneg hz hz
    exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
  omega

/-- Weighted Cauchy inequality from summing (fᵢ−fⱼ)² ≥ 0 over all pairs. -/
theorem weighted_square (xs : List ι) (w f : ι → Int) (hw : ∀ i ∈ xs, 0 ≤ w i) :
    total xs (fun i => w i*f i) * total xs (fun i => w i*f i) ≤
      total xs w * total xs (fun i => w i*(f i*f i)) := by
  apply Int.le_of_mul_le_mul_left _ (by decide : (0 : Int) < 2)
  rw [← product_mean, Int.mul_comm (total xs w), ← marginal, ← symmetrize, ← symmetrize]
  apply list_mono
  intro i hi
  apply list_mono
  intro j hj
  exact Int.mul_le_mul_of_nonneg_left (pair_square (f i) (f j))
    (Int.mul_nonneg (hw i hi) (hw j hj))

end Minc.Average
