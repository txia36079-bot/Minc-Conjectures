import PairDeviation

/-! Clearing the positive denominator D in V ≤ U²/D leaves (U-D)².
A uniform bound on that square controls the negative residual. -/
namespace Minc

theorem residual_square (P m U D : Int)
    (hu : -m ≤ U-P ∧ U-P ≤ m) (hd : -m ≤ D-P ∧ D-P ≤ m) :
    (U-D)*(U-D) ≤ 4*(m*m) := by
  have h := pair_product_lower (U-D) (-(U-D)) (m+m) (by omega) (by omega)
  simp only [Int.add_mul, Int.mul_add, Int.mul_neg] at h
  omega

theorem residual_lower (P m U D V : Int) (hm : m < P)
    (hu : -m ≤ U-P ∧ U-P ≤ m) (hd : -m ≤ D-P ∧ D-P ≤ m)
    (h : V*D ≤ U*U) :
    -(4*(m*m)) ≤ (P-m)*(2*U-D-V) := by
  have hs := residual_square P m U D hu hd
  by_cases e : 0 ≤ 2*U-D-V
  · have t := Int.mul_nonneg (show 0 ≤ P-m by omega) e
    have b := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m by omega)
    omega
  have t := Int.mul_le_mul_of_nonneg_left (show P-m ≤ D by omega)
    (show 0 ≤ -(2*U-D-V) by omega)
  rw [Int.neg_mul, Int.neg_mul, Int.mul_comm _ (P-m), Int.mul_comm _ D] at t
  have aux : -(4*(m*m)) ≤ D*(2*U-D-V) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm U D] at hs
    rw [Int.mul_sub, Int.mul_sub, Int.mul_left_comm D 2, Int.mul_comm D V]
    omega
  omega

end Minc
