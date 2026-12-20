import Std
namespace Minc

private theorem cap_product (x y m : Int) (hx : -m ≤ x ∧ x ≤ m)
    (hy : -(2*m) ≤ y ∧ y ≤ 2*m) : x*y ≤ 2*(m*m) := by
  have a := Int.mul_nonneg (show 0 ≤ m-x by omega) (show 0 ≤ 2*m+y by omega)
  have b := Int.mul_nonneg (show 0 ≤ m+x by omega) (show 0 ≤ 2*m-y by omega)
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_left_comm m 2 m] at a b
  omega

theorem tilt_cap (P k m d c T : Int) (hp : 0 < P) (hk : 0 < k)
    (hd : 0 < d) (hc : 0 < c) (hm : 0 ≤ m)
    (width : 1000*m ≤ P) (floor : P*P ≤ k*(m*m))
    (bd : P-m ≤ d ∧ d ≤ P+m) (bc : P-m ≤ k*c ∧ k*c ≤ P+m)
    (ht : k*T ≤ (d-P)*(d-k*c)+2*c*d) : P*T ≤ 36*c*m*m := by
  have diff := cap_product (d-P) (d-k*c) m (by omega) (by omega)
  have cd : c*d ≤ 4*(m*m) := by
    have prod := Int.mul_le_mul (show k*c ≤ 2*P by omega) (show d ≤ 2*P by omega)
      (Int.le_of_lt hd) (by omega)
    rw [Int.mul_assoc k, show 2*P*(2*P) = 4*(P*P) by
      rw [show (4:Int) = 2*2 by rfl]; ac_rfl] at prod
    apply Int.le_of_mul_le_mul_left _ hk
    rw [Int.mul_left_comm k 4]
    omega
  rw [Int.mul_assoc 2] at ht
  have mm := Int.mul_nonneg hm hm
  have left := Int.mul_le_mul_of_nonneg_left (show k*T ≤ 10*(m*m) by omega) (Int.le_of_lt hp)
  have right := Int.mul_le_mul_of_nonneg_right (show P ≤ 2*(k*c) by omega) mm
  have nn := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hk hc)) mm
  rw [Int.mul_left_comm P k, Int.mul_left_comm P 10] at left
  rw [Int.mul_assoc 2] at right
  apply Int.le_of_mul_le_mul_left _ hk
  rw [show k*(36*c*m*m) = 36*(k*c*(m*m)) by ac_rfl]
  omega

end Minc
