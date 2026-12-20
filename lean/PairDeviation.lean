import Curvature

/-! The positive excess of a pair of opposite overlaps is second order. -/
namespace Minc

theorem pair_product_lower (x y m : Int) (hx : -m ≤ x ∧ x ≤ m)
    (hy : -m ≤ y ∧ y ≤ m) : -(m*m) ≤ x*y := by
  have h₁ := Int.mul_nonneg (Int.sub_nonneg_of_le hx.2) (Int.sub_nonneg_of_le hy.2)
  have h₂ := Int.mul_nonneg (show 0 ≤ m+x by omega) (show 0 ≤ m+y by omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add] at h₁ h₂
  omega

theorem pair_deviation (U V P m : Int) (hU : -m ≤ U-P ∧ U-P ≤ m)
    (hV : -m ≤ V-P ∧ V-P ≤ m) (hc : U*V ≤ P*P) :
    P*(U+V-2*P) ≤ m*m := by
  have h := pair_product_lower _ _ m hU hV
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm U P] at h
  rw [Int.mul_sub, Int.mul_add, Int.mul_left_comm P 2]
  omega

theorem overlap_deviation {n : Nat} (A : Matrix n) (u s : Fin n) (m : Int)
    (hus : u ≠ s)
    (hU : -m ≤ (overlapNum A u s : Int)-per A ∧ (overlapNum A u s : Int)-per A ≤ m)
    (hV : -m ≤ (overlapNum A s u : Int)-per A ∧ (overlapNum A s u : Int)-per A ≤ m) :
    (per A : Int)*((overlapNum A u s : Int)+overlapNum A s u-2*per A) ≤ m*m := by
  have hc := Int.ofNat_le.mpr (curvature A u s hus)
  simp only [Int.natCast_mul] at hc
  exact pair_deviation _ _ _ m hU hV hc

end Minc
