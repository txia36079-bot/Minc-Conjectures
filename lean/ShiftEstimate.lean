import CoordinateShift

namespace Minc.Schur

/-- Apply an orthogonal estimate to the integral coordinate shift and
clear both occurrences of the pivot in the square. -/
theorem shift_estimate {ι : Type} (B : Form ι) (a e y x : Vec ι) (i : ι)
    (P C W D : Int) (ha : 0 < B.K a a)
    (h : ∀ z, B.K e z = 0 →
      let X := z i * (D*W) - B.K x z
      (2*(P*P*X))*(2*(P*P*X)) ≤ C*C*W*W*W*D*(-B.K z z)) :
    let R := B.K a a * ((B.K e a*y i - B.K e y*a i)*(D*W)) -
      (B.K a x*M B a e y - B.K e a*M B a x y)
    (2*(P*P*R))*(2*(P*P*R)) ≤
      C*C*W*W*W*D*B.K a a*((B.K e a)^2*M B a y y - (M B a e y)^2) := by
  let z := coordinateShift B a e y
  let X := z i * (D*W) - B.K x z
  let A := B.K a a
  have hs : (2*(P*P*X))*(2*(P*P*X)) ≤ C*C*W*W*W*D*(-B.K z z) :=
    h z (coordinate_orthogonal B a e y)
  dsimp only
  rw [← coordinate_mixed B a e y x, ← Int.mul_sub, ← coordinate_square,
    ← Int.mul_neg]
  change (2*(P*P*(A*X)))*(2*(P*P*(A*X))) ≤ C*C*W*W*W*D*A*(A*(-B.K z z))
  calc
    _ = A*A*((2*(P*P*X))*(2*(P*P*X))) := by ac_rfl
    _ ≤ A*A*(C*C*W*W*W*D*(-B.K z z)) :=
      Int.mul_le_mul_of_nonneg_left hs (Int.le_of_lt (Int.mul_pos ha ha))
    _ = _ := by ac_rfl

end Minc.Schur
