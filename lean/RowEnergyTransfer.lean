import Std

namespace Minc

private theorem row_sq_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))

/-- Transfer a quadratic error bound while both diagonal values lie
between one half and twice the permanent. -/
theorem row_energy_transfer (P e B C a g x y z w : Int)
    (hp : 0 < P) (hc : 0 ≤ C) (ha : P ≤ 2*a) (ua : a ≤ 2*P)
    (hg : P ≤ 2*g) (ug : g ≤ 2*P) (hx : -B*e ≤ x ∧ x ≤ B*e)
    (hz : P*z ≤ C*e*e) (transfer : a*a*(y*y+g*w) ≤ 3*g*g*(x*x+a*z)) :
    P*w ≤ 96*(B*B+2*C)*e*e := by
  let D := (B*B+2*C)*e*e
  have nn : 0 ≤ D := by
    unfold D
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (Int.add_nonneg (row_sq_nonneg _) (by omega)) (row_sq_nonneg _)
  have pa : 0 < a := by omega
  have pg : 0 < g := by omega
  have xx : x*x ≤ B*B*e*e := by
    rw [show B*B*e*e = B*e*(B*e) by ac_rfl]
    rw [Int.neg_mul] at hx
    have pos : 0 ≤ B*e := by omega
    by_cases h : 0 ≤ x
    · exact Int.mul_le_mul hx.2 hx.2 h pos
    have m : -x ≤ B*e := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using
      Int.mul_le_mul m m (by omega) pos
  have az : a*z ≤ 2*C*e*e := by
    by_cases p : 0 ≤ z
    · have h := Int.mul_le_mul_of_nonneg_right ua p
      rw [Int.mul_assoc 2] at h
      rw [Int.mul_assoc 2, Int.mul_assoc 2]
      omega
    have h := Int.mul_le_mul_of_nonneg_left (show z ≤ 0 by omega) (Int.le_of_lt pa)
    rw [Int.mul_zero] at h
    rw [Int.mul_assoc]
    exact Int.le_trans h (Int.mul_nonneg (by omega) (row_sq_nonneg _))
  have top : x*x+a*z ≤ D := by
    unfold D
    rw [Int.add_mul, Int.add_mul]
    exact Int.add_le_add xx az
  have ratio : 3*g*g ≤ 48*(a*a) := by
    have cmp : g ≤ 4*a := by omega
    have sq := Int.mul_le_mul cmp cmp (Int.le_of_lt pg) (by omega)
    rw [show 4*a*(4*a) = 16*(a*a) by rw [show (16:Int)=4*4 by decide]; ac_rfl] at sq
    rw [Int.mul_assoc 3]
    omega
  have gg : 0 ≤ 3*g*g := Int.mul_nonneg (by omega) (Int.le_of_lt pg)
  have v : y*y+g*w ≤ 48*D := by
    apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pa pa)
    apply Int.le_trans transfer
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left top gg)
    rw [Int.mul_left_comm (a*a) 48, ← Int.mul_assoc 48]
    exact Int.mul_le_mul_of_nonneg_right ratio nn
  rw [Int.mul_assoc 96, Int.mul_assoc 96]
  change P*w ≤ 96*D
  by_cases p : 0 ≤ w
  · have h := Int.mul_le_mul_of_nonneg_right hg p
    rw [Int.mul_assoc 2] at h
    have := row_sq_nonneg y
    omega
  · have h := Int.mul_le_mul_of_nonneg_left (show w ≤ 0 by omega) (Int.le_of_lt hp)
    rw [Int.mul_zero] at h
    omega

end Minc
