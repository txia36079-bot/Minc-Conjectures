import BandBackground
import SchurCS

namespace Minc.Schur
variable {ι : Type} (B : Form ι) (a e y : Vec ι)

/-- Clear the denominator when projecting y along a onto K(e,·) = 0. -/
def coordinateShift : Vec ι := diff (B.K e a) (B.K e y) y a

theorem coordinate_orthogonal : B.K e (coordinateShift B a e y) = 0 := by
  unfold coordinateShift
  rw [B.symm, B.lin, B.symm y e, B.symm a e, Int.mul_comm, Int.sub_self]

theorem coordinate_mixed (x : Vec ι) :
    B.K a a * B.K x (coordinateShift B a e y) =
    B.K a x * M B a e y - B.K e a * M B a x y := by
  unfold coordinateShift M
  rw [B.symm x (diff _ _ _ _), B.lin, B.symm y x, B.symm a e]
  simp only [Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem coordinate_square :
    -(B.K a a * B.K (coordinateShift B a e y) (coordinateShift B a e y)) =
    (B.K e a)^2 * M B a y y - (M B a e y)^2 := by
  unfold coordinateShift M
  rw [B.lin, B.symm y (diff _ _ _ _), B.symm a (diff _ _ _ _), B.lin, B.lin,
    B.symm y a, B.symm a e]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- The identities above need no assumption on e. Isotropy makes the
right side of the square identity a Schur Gram determinant. -/
theorem coordinate_nonneg (hee : B.K e e = 0) (ps : ∀ x, 0 ≤ M B a x x) :
    0 ≤ -(B.K a a * B.K (coordinateShift B a e y) (coordinateShift B a e y)) := by
  have h := cauchy B a ps e y
  have eq : M B a e e = B.K e a * B.K e a := by
    unfold M
    rw [hee, B.symm a e, Int.mul_zero, Int.sub_zero]
  rw [eq] at h
  rw [coordinate_square]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  exact Int.sub_nonneg_of_le h

end Minc.Schur
