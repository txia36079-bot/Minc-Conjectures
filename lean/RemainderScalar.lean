import Std

namespace Minc

private theorem rem_sq {x y : Int} (hx : 0 ≤ x) (h : x ≤ y) : x*x ≤ y*y :=
  Int.mul_le_mul h h hx (Int.le_trans hx h)

private theorem rem_square_nn (x : Int) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))

/-- The three scale comparisons imply W³ D d ≤ 32 U². -/
private theorem rem_scale (W D d c U k : Int) (hw : 0 < W) (hD : 0 < D)
    (hd : 0 < d) (hc : 0 < c)
    (h₁ : W*c ≤ 4*k*D) (h₂ : k*c ≤ 2*d) (h₃ : d*D*W ≤ 2*U*c) :
    W*W*W*D*d ≤ 32*U*U := by
  have dw := Int.mul_pos (Int.mul_pos hd hD) hw
  have z : W*c*c ≤ 8*d*D := by
    calc
      _ ≤ 4*k*D*c := Int.mul_le_mul_of_nonneg_right h₁ (Int.le_of_lt hc)
      _ = 4*D*(k*c) := by ac_rfl
      _ ≤ 4*D*(2*d) := Int.mul_le_mul_of_nonneg_left h₂
        (Int.le_of_lt (Int.mul_pos (by decide) hD))
      _ = _ := by rw [show (8:Int) = 4*2 by rfl]; ac_rfl
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos hc hc)
  calc
    _ = (W*c*c)*(W*W*D*d) := by ac_rfl
    _ ≤ 8*d*D*(W*W*D*d) := Int.mul_le_mul_of_nonneg_right z
      (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos hw hw) hD) hd))
    _ = 8*(d*D*W*(d*D*W)) := by ac_rfl
    _ ≤ 8*(2*U*c*(2*U*c)) :=
      Int.mul_le_mul_of_nonneg_left (rem_sq (Int.le_of_lt dw) h₃) (by decide)
    _ = _ := by rw [show (32:Int) = 8*2*2 by rfl]; ac_rfl

theorem remainder_scalar (C W D d c U k G T R P : Int)
    (_hC : 0 ≤ C) (hw : 0 < W) (hD : 0 < D) (hd : 0 < d) (hc : 0 < c)
    (_hU : 0 < U) (_hk : 0 < k) (hg : 0 ≤ G) (_hp : 0 < P)
    (h₁ : W*c ≤ 4*k*D) (h₂ : k*c ≤ 2*d) (h₃ : d*D*W ≤ 2*U*c)
    (bound : (2*(P*P*R))^2 ≤ C*C*W*W*W*D*d*(c^2*G-T^2)) :
    (P*P*R)^2 ≤ 8*C*C*U*U*c*c*G := by
  have sc := rem_scale W D d c U k hw hD hd hc h₁ h₂ h₃
  have a := rem_square_nn C
  have b := Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hw hw) hw) hD) hd)
  have t := rem_square_nn T
  have g := Int.mul_nonneg (Int.mul_nonneg a (rem_square_nn c)) hg
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at bound ⊢
  apply Int.le_of_mul_le_mul_left _ (show (0:Int) < 4 by decide)
  calc
    _ = 2*(P*P*R)*(2*(P*P*R)) := by rw [show (4:Int) = 2*2 by rfl]; ac_rfl
    _ ≤ C*C*W*W*W*D*d*(c*c*G-T*T) := bound
    _ = C*C*(W*W*W*D*d)*(c*c*G-T*T) := by ac_rfl
    _ ≤ C*C*(W*W*W*D*d)*(c*c*G) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg a b)
    _ = W*W*W*D*d*(C*C*(c*c)*G) := by ac_rfl
    _ ≤ 32*U*U*(C*C*(c*c)*G) := Int.mul_le_mul_of_nonneg_right sc g
    _ = _ := by rw [show (32:Int) = 4*8 by rfl]; ac_rfl

end Minc
