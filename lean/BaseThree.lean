import Std

/-!
Three-column base of the signature argument. The off-diagonal weights are
A=H₂₃, B=H₁₃, C=H₁₂. Clearing the pivot A*b+B*a gives a sum of squares.
-/
namespace Minc

private theorem square_nonneg_three (x : Int) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have h : 0 ≤ -x := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg h h

theorem three_identity (A B C a b c x y z : Int) :
    (A*b + B*a) * (x * (B*z + C*y) + y * (A*z + C*x) + z * (A*y + B*x)) +
      2 * (c * ((B*x+A*y)*(B*x+A*y)) + C * (B*b*(x*x) + A*a*(y*y))) =
    2 * ((B*x+A*y) * (x * (B*c + C*b) + y * (A*c + C*a) + z * (A*b + B*a))) := by
  rw [show (2 : Int) = 1 + 1 by rfl]
  simp only [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  omega

theorem base_three (A B C a b c x y z : Int) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ortho : x * (B*c + C*b) + y * (A*c + C*a) + z * (A*b + B*a) = 0) :
    x * (B*z + C*y) + y * (A*z + C*x) + z * (A*y + B*x) ≤ 0 := by
  have pivot := Int.add_pos (Int.mul_pos hA hb) (Int.mul_pos hB ha)
  have s := Int.add_nonneg
    (Int.mul_nonneg (Int.le_of_lt hc) (square_nonneg_three (B*x + A*y)))
    (Int.mul_nonneg (Int.le_of_lt hC) (Int.add_nonneg
      (Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hB hb)) (square_nonneg_three x))
      (Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hA ha)) (square_nonneg_three y))))
  have h := three_identity A B C a b c x y z
  rw [ortho, Int.mul_zero, Int.mul_zero] at h
  apply Int.le_of_mul_le_mul_left _ pivot
  rw [Int.mul_zero]
  omega

end Minc
