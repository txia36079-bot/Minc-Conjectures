import RowDifference
import Coordinate

namespace Minc
variable {n : Nat} (A : Matrix n) (u s j a : Fin n)

/-- Exact conversion between the two-coordinate minor difference and the
difference of the tilt numerators. All quantities have common denominators cleared. -/
theorem energy_delta_identity :
    (overlapNum A u s : Int) * (minorDiff A u s j - minorDiff A u s a) =
      ((overlapNum A u s : Int) - per A) * ((minor A [u] [j] : Int) - minor A [u] [a]) +
      tiltNum A u s j - tiltNum A u s a := by
  simp only [minorDiff, tiltNum, Int.sub_mul, Int.mul_sub]
  omega

private theorem product_bound (x y r m : Int)
    (hx : -r ≤ x ∧ x ≤ r) (hy : -(2*m) ≤ y ∧ y ≤ 2*m) :
    -(2*r*m) ≤ x*y ∧ x*y ≤ 2*r*m := by
  have h : 0 ≤ 2*m := by omega
  have e : 2*r*m = r*(2*m) := by ac_rfl
  rw [e]
  by_cases p : 0 ≤ x
  · have lo := Int.mul_le_mul_of_nonneg_left hy.1 p
    have hi := Int.mul_le_mul_of_nonneg_left hy.2 p
    have top := Int.mul_le_mul_of_nonneg_right hx.2 h
    rw [Int.mul_neg] at lo
    omega
  · have hn : 0 ≤ -x := by omega
    have lo := Int.mul_le_mul_of_nonneg_left hy.1 hn
    have hi := Int.mul_le_mul_of_nonneg_left hy.2 hn
    have top := Int.mul_le_mul_of_nonneg_right (show -x ≤ r by omega) h
    simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg] at lo hi top
    omega

theorem energy_delta (k : Nat) (m r : Int)
    (hj : (per A:Int)-m ≤ (k:Int)*minor A [u] [j] ∧
      (k:Int)*minor A [u] [j] ≤ (per A:Int)+m)
    (ha : (per A:Int)-m ≤ (k:Int)*minor A [u] [a] ∧
      (k:Int)*minor A [u] [a] ≤ (per A:Int)+m)
    (hd : -r ≤ (overlapNum A u s:Int)-per A ∧ (overlapNum A u s:Int)-per A ≤ r) :
    let E := (k:Int)*overlapNum A u s*(minorDiff A u s j - minorDiff A u s a) -
      (k:Int)*(tiltNum A u s j - tiltNum A u s a)
    (-(2*r*m) ≤ E ∧ E ≤ 2*r*m) := by
  intro E
  have eq : E = ((overlapNum A u s:Int)-per A) *
      ((k:Int)*minor A [u] [j] - (k:Int)*minor A [u] [a]) := by
    unfold E
    rw [Int.mul_assoc, energy_delta_identity, Int.mul_sub, Int.mul_add,
      Int.mul_sub (k:Int) (tiltNum A u s j), Int.mul_left_comm (k:Int)
      ((overlapNum A u s:Int)-per A), Int.mul_sub]
    omega
  rw [eq]
  exact product_bound _ _ _ _ hd (by omega)

end Minc
