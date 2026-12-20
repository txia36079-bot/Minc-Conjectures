import RawEnergy
import RowMass

namespace Minc.Raw
open Average
variable {n k : Nat}

private theorem weighted_abs (xs : List (Fin n)) (f g : Fin n → Int) (E : Int)
    (h : ∀ i, ((f i*g i).natAbs : Int) ≤ (f i).natAbs * E) :
    let B := total xs (fun i => ((f i).natAbs : Int)) * E
    let S := total xs (fun i => f i * g i);
    -B ≤ S ∧ S ≤ B := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    have head := h i
    simp only [total, List.map_cons, List.sum_cons, Int.add_mul] at ih ⊢
    omega

/-- A pointwise bound only on the union of the two row supports is
enough, because all remaining coordinates have zero difference. -/
theorem error_bound (A : Matrix n) (u s : Fin n) (ha : Regular A k)
    (y : Fin n → Int) (E : Int) (he : 0 ≤ E)
    (h : ∀ i, 0 < A u i ∨ 0 < A s i →
      -E ≤ residual A u s k i y ∧ residual A u s k i y ≤ E) :
    -(2*(k : Int)*E) ≤ error A u s k (rowDiff A u s) y ∧
    error A u s k (rowDiff A u s) y ≤ 2*(k : Int)*E := by
  have point (i : Fin n) :
      ((rowDiff A u s i * residual A u s k i y).natAbs : Int) ≤
        (rowDiff A u s i).natAbs * E := by
    by_cases support : 0 < A u i ∨ 0 < A s i
    · have hi := h i support
      rw [Int.natAbs_mul, Int.natCast_mul]
      exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_nonneg _)
    · have z : rowDiff A u s i = 0 := by unfold rowDiff; omega
      simp [z]
  have sum := weighted_abs (List.finRange n) (rowDiff A u s) (fun i => residual A u s k i y) E point
  have mass := Int.mul_le_mul_of_nonneg_right (row_mass_abs A u s ha) he
  exact ⟨Int.le_trans (Int.neg_le_neg mass) sum.1, Int.le_trans sum.2 mass⟩

end Minc.Raw
