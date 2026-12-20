import Cancellation
import OverlapBound
import Positive

namespace Minc
variable {n k q : Nat} {A : Matrix n} {r : Int} {u s : Fin n}

/-- Reversing an overlap costs only a linear error when r ≥ P/k. -/
theorem narrow_reverse (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (rr : 0 ≤ r) (width : 10*r ≤ (per A:Int))
    (kr : (per A:Int) ≤ (k:Int)*r) (band : InBand A r s u) :
    InBand A (10*r) u s := by
  let P := (per A:Int)
  let X := (overlapNum A u s:Int)
  let Y := (overlapNum A s u:Int)
  have hp : 0 < P := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have ky : 0 < (k:Int) := by omega
  change 10*r ≤ P at width
  change P ≤ (k:Int)*r at kr
  change -r ≤ Y-P ∧ Y-P ≤ r at band
  have low : 2*P-2*r ≤ X+Y := by
    have h := Int.ofNat_le.mpr (overlap_lower_sum A u s hm (by omega) hus)
    simp only [Int.natCast_add, Int.natCast_mul, show ((2:Nat):Int) = 2 by decide] at h
    change (k:Int)*P + k*P ≤ (k:Int)*(X+Y) + 2*P at h
    apply Int.le_of_mul_le_mul_left _ ky
    rw [Int.mul_sub, Int.mul_left_comm _ 2, Int.mul_left_comm (k:Int) 2 r]
    omega
  have high : X ≤ P+2*r := by
    have gap := gap_nonneg A u s hus
    change 0 ≤ P*P-X*Y at gap
    apply Int.le_of_mul_le_mul_right _ (by omega : 0 < Y)
    have lo := Int.mul_le_mul_of_nonneg_left (show P-r ≤ Y by omega)
      (show 0 ≤ P+2*r by omega)
    have v := Int.mul_le_mul_of_nonneg_left (show 2*r ≤ P by omega) rr
    rw [Int.mul_left_comm r 2] at v
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm P r, Int.mul_assoc 2,
      Int.mul_assoc 2] at lo
    omega
  change -(10*r) ≤ X-P ∧ X-P ≤ 10*r
  omega

end Minc
