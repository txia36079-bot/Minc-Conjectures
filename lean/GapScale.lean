import Cancellation
import OverlapBound

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

private theorem gap_scalar (k P d G m : Int) (hk : 0 < k) (hp : 0 ≤ P) (hm : 0 ≤ m)
    (width : 1000*m ≤ P) (floor : P*P ≤ k*(m*m))
    (band : -m ≤ d-P ∧ d-P ≤ m)
    (h : k*G ≤ k*((d-P)*(d-P)) + 2*d*P) : G ≤ (3*m)*(3*m) := by
  have bound : (d-P)*(d-P) ≤ m*m := by
    by_cases hd : 0 ≤ d-P
    · exact Int.mul_le_mul band.2 band.2 hd hm
    have e : -(d-P) ≤ m := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using
      Int.mul_le_mul e e (by omega) hm
  have hs := Int.mul_le_mul_of_nonneg_left bound (Int.le_of_lt hk)
  have hd := Int.mul_le_mul_of_nonneg_right (show d ≤ 2*P by omega) hp
  rw [Int.mul_assoc 2] at hd h
  have nn := Int.mul_nonneg (Int.le_of_lt hk) (Int.mul_nonneg hm hm)
  apply Int.le_of_mul_le_mul_left _ hk
  rw [show 3*m*(3*m) = 9*(m*m) by rw [show (9:Int) = 3*3 by decide]; ac_rfl,
    Int.mul_left_comm k 9]
  omega

/-- A single directed overlap in the band controls the curvature numerator.
The proof also covers the degenerate degree-zero case. -/
theorem gap_scale (hm : LocalMinimum A k q) (budget : q*3 ≤ k) (hus : u ≠ s)
    (mm : 0 ≤ m) (width : 1000*m ≤ (per A : Int))
    (floor : (per A : Int)*per A ≤ (k:Int)*(m*m)) (band : InBand A m u s) :
    gapNum A u s ≤ (3*m)*(3*m) := by
  by_cases hk : 0 < k
  · exact gap_scalar k (per A) (overlapNum A u s) (gapNum A u s) m (Int.ofNat_pos.mpr hk)
      (Int.ofNat_nonneg _) mm width floor band (gap_upper A u s hm (by omega) hus)
  have kz : (k : Int) = 0 := by omega
  rw [kz, Int.zero_mul] at floor
  have lo := Int.mul_nonneg (Int.ofNat_nonneg (overlapNum A u s)) (Int.ofNat_nonneg (overlapNum A s u))
  have nn : 0 ≤ 3*m := by omega
  have := Int.mul_nonneg nn nn
  unfold gapNum
  omega

end Minc
