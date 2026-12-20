import Std

namespace Minc

/-- Remove the nonnegative correction term using the upper bounds
on the column mass and the second minor. -/
theorem unit_reduce (P m c cj d h a : Int) (hp : 0 < P) (hm : 0 ≤ m)
    (hc : 0 < c) (hj : 0 < cj) (_hd : 0 < d) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (_width : 1000*m ≤ P) (rough : d*h ≤ 2*c*cj) (cap : P*c*a ≤ m*d)
    (point : -(42*m*c*cj) ≤ P*(c*cj-d*h+c*h*a) ∧
      P*(c*cj-d*h+c*h*a) ≤ 42*m*c*cj) :
    -(44*m*c*cj) ≤ P*(c*cj-d*h) ∧ P*(c*cj-d*h) ≤ 44*m*c*cj := by
  have err : P*(c*h*a) ≤ 2*(m*c*cj) := by
    calc
      _ = P*c*a*h := by ac_rfl
      _ ≤ m*d*h := Int.mul_le_mul_of_nonneg_right cap hh
      _ = m*(d*h) := Int.mul_assoc _ _ _
      _ ≤ m*(2*c*cj) := Int.mul_le_mul_of_nonneg_left rough hm
      _ = 2*(m*c*cj) := by ac_rfl
  have pos := Int.mul_nonneg (Int.le_of_lt hp)
    (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hc) hh) ha)
  have nn := Int.mul_nonneg (Int.mul_nonneg hm (Int.le_of_lt hc)) (Int.le_of_lt hj)
  rw [Int.mul_add, Int.mul_assoc 42, Int.mul_assoc 42] at point
  rw [Int.mul_assoc 44, Int.mul_assoc 44]
  omega

end Minc
