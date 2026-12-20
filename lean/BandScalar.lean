import Std

namespace Minc

/-- Transfer the two relative quadratic bounds to the common scale h. -/
theorem band_scalar (P D T U V g h m X Y W : Int)
    (pP : 0 < P) (pD : 0 < D) (pT : 0 < T) (_pU : 0 < U) (pV : 0 < V)
    (pg : 0 < g) (ph : 0 < h) (pm : 0 ≤ m)
    (_pX : 0 ≤ X) (_pY : 0 ≤ Y) (_pW : 0 ≤ W)
    (ratio : g*V ≤ 3*h*U)
    (hx : P*P*X ≤ 400*m*m*U*U)
    (hy : P*P*Y ≤ 400*m*m*V*V)
    (hu : U*U ≤ 2*D*T)
    (hw : D*T*W ≤ 6*(g*g*Y+h*h*X)) :
    P*P*W ≤ 48000*m*m*h*h := by
  have gv := Int.le_of_lt (Int.mul_pos pg pV)
  have g2 := Int.le_of_lt (Int.mul_pos pg pg)
  have h2 := Int.le_of_lt (Int.mul_pos ph ph)
  have m2 := Int.mul_nonneg pm pm
  have pp := Int.le_of_lt (Int.mul_pos pP pP)
  have sq := Int.mul_le_mul ratio ratio gv (Int.le_trans gv ratio)
  have s : g*g*(V*V) ≤ 9*(h*h*(U*U)) := by
    rw [show (9 : Int) = 3*3 from rfl]
    calc
      _ = g*V*(g*V) := by ac_rfl
      _ ≤ 3*h*U*(3*h*U) := sq
      _ = _ := by ac_rfl
  have a : P*P*(g*g*Y) ≤ 400*(m*m*(g*g*(V*V))) := by
    calc
      _ = g*g*(P*P*Y) := by ac_rfl
      _ ≤ g*g*(400*m*m*V*V) := Int.mul_le_mul_of_nonneg_left hy g2
      _ = _ := by ac_rfl
  have b : P*P*(h*h*X) ≤ 400*(m*m*(h*h*(U*U))) := by
    calc
      _ = h*h*(P*P*X) := by ac_rfl
      _ ≤ h*h*(400*m*m*U*U) := Int.mul_le_mul_of_nonneg_left hx h2
      _ = _ := by ac_rfl
  have c := Int.mul_le_mul_of_nonneg_left s m2
  rw [Int.mul_left_comm (m*m) 9] at c
  have d := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hu h2) m2
  rw [Int.mul_assoc 2, Int.mul_left_comm (h*h) 2, Int.mul_left_comm (m*m) 2] at d
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pD pT)
  calc
    _ = P*P*(D*T*W) := by ac_rfl
    _ ≤ P*P*(6*(g*g*Y+h*h*X)) := Int.mul_le_mul_of_nonneg_left hw pp
    _ ≤ 48000*(m*m*(h*h*(D*T))) := by
      rw [Int.mul_left_comm (P*P) 6, Int.mul_add (P*P)]
      omega
    _ = _ := by ac_rfl

end Minc
