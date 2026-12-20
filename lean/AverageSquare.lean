import WeightedSquare
import Average

namespace Minc.Average
variable {ι : Type}

private theorem compare_total (xs : List ι) (f g : ι → Int) (h : ∀ i ∈ xs, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    exact Int.add_le_add (h i (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

private theorem pull_left (xs : List ι) (c : Int) (f : ι → Int) :
    total xs (fun i => c * f i) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.mul_add] at *
    rw [ih]

private theorem nonnegative_total (xs : List ι) (w : ι → Int) (hw : ∀ i ∈ xs, 0 ≤ w i) :
    0 ≤ total xs w := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    exact Int.add_nonneg (hw i (by simp)) (ih (fun j hj => hw j (List.mem_cons_of_mem i hj)))

/-- Apply weighted Cauchy first to the inner means and then to their
weighted sum. The pairwise square bound depends only on the first index. -/
theorem average_square (xs : List ι) (w : ι → Int) (F : ι → ι → Int) (B : ι → Int)
    (hw : ∀ i ∈ xs, 0 ≤ w i)
    (h : ∀ i ∈ xs, ∀ j ∈ xs, (F i j + F j i)*(F i j + F j i) ≤ B i) :
    (2*average xs w F)*(2*average xs w F) ≤
      total xs w * total xs w * (total xs (fun i => w i*B i) * total xs w) := by
  let G := fun i j => F i j + F j i
  let f := fun i => total xs (fun j => w j * G i j)
  let W := total xs w
  have nn : 0 ≤ W := nonnegative_total xs w hw
  have inner (i : ι) (hi : i ∈ xs) : f i*f i ≤ W*(B i*W) := by
    apply Int.le_trans (weighted_square xs w (G i) hw)
    apply Int.mul_le_mul_of_nonneg_left _ nn
    unfold W
    rw [← pull_left]
    apply compare_total
    intro j hj
    rw [Int.mul_comm (B i)]
    exact Int.mul_le_mul_of_nonneg_left (h i hi j hj) (hw j hj)
  have avg : 2*average xs w F = total xs (fun i => w i * f i) := by
    rw [← symmetrize]
    unfold average
    simp only [Int.mul_assoc,pull_left]
    rfl
  rw [avg]
  apply Int.le_trans (weighted_square xs w f hw)
  rw [Int.mul_assoc W W,← marginal]
  apply Int.mul_le_mul_of_nonneg_left _ nn
  unfold average
  rw [← pull_left]
  apply compare_total
  intro i hi
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left (inner i hi) (hw i hi))
  have eq : total xs (fun j => w i*w j*B i) = w i*(B i*W) := by
    unfold W
    rw [← pull_left,← pull_left]
    apply congrArg (total xs)
    funext j
    ac_rfl
  rw [eq,Int.mul_left_comm (w i) W]
  exact Int.le_refl _

end Minc.Average
