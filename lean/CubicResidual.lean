import RemainderScalar

namespace Minc

private theorem cubic_unsquare (x y : Int) (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  apply Int.le_of_not_gt
  intro lt
  have a := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt lt) hy
  have b := Int.mul_lt_mul_of_pos_right lt (Int.lt_of_le_of_lt hy lt)
  omega

/-- Transfer the quadratic remainder bound to the k² scale. The factor
three dominates sqrt(8), and the first-minor cap absorbs k*c. -/
theorem cubic_residual (P k c U R m g G : Int)
    (hp : 0 < P) (hk : 0 < k) (hc : 0 < c) (hu : 0 < U)
    (hm : 0 ≤ m) (hg : 0 ≤ g) (hG : 0 ≤ G)
    (cap : k*c ≤ 2*P) (sq : G ≤ g*g)
    (bound : let C := 440*440*8000*m*m; (P*P*R)^2 ≤ 8*C*C*U*U*c*c*G) :
    -(10000000000*k*m*m*U*g) ≤ P*(k*k*R) ∧
      P*(k*k*R) ≤ 10000000000*k*m*m*U*g := by
  let C := 440*440*8000*m*m
  have hC : 0 ≤ C := Int.mul_nonneg (Int.mul_nonneg (by decide) hm) hm
  have hU := Int.le_of_lt hu
  have hK := Int.le_of_lt hk
  have h := Int.mul_nonneg (Int.mul_nonneg hC hU) (Int.le_of_lt hc)
  have pos : 0 ≤ 3*(C*U*c)*g := Int.mul_nonneg (Int.mul_nonneg (by decide) h) hg
  have e : P*P*R*(P*P*R) ≤ 3*(C*U*c)*g*(3*(C*U*c)*g) := by
    have hh := Int.mul_nonneg h h
    calc
      _ ≤ 8*C*C*U*U*c*c*G := by simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using bound
      _ = 8*(C*U*c*(C*U*c))*G := by ac_rfl
      _ ≤ 9*(C*U*c*(C*U*c))*(g*g) := Int.mul_le_mul
        (Int.mul_le_mul_of_nonneg_right (by decide) hh) sq hG
        (Int.mul_nonneg (by decide) hh)
      _ = _ := by rw [show (9:Int) = 3*3 by decide]; ac_rfl
  have high := cubic_unsquare _ _ pos e
  have low := cubic_unsquare (-(P*P*R)) _ pos (by
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using e)
  have factor : k*k*(3*(C*U*c)*g) ≤ P*(10000000000*k*m*m*U*g) := by
    have a := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int) ≤ 3) hK) hC)
      (Int.mul_nonneg hU hg)
    have b := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hp) hK)
      (Int.mul_nonneg (Int.mul_nonneg hm hm) (Int.mul_nonneg hU hg))
    calc
      _ = (k*c)*(3*k*C*(U*g)) := by ac_rfl
      _ ≤ (2*P)*(3*k*C*(U*g)) := Int.mul_le_mul_of_nonneg_right cap a
      _ = (2*3*440*440*8000)*(P*k*(m*m*(U*g))) := by unfold C; ac_rfl
      _ ≤ 10000000000*(P*k*(m*m*(U*g))) := Int.mul_le_mul_of_nonneg_right (by decide) b
      _ = _ := by ac_rfl
  have lo := Int.le_trans (Int.mul_le_mul_of_nonneg_left low (Int.mul_nonneg hK hK)) factor
  have hi := Int.le_trans (Int.mul_le_mul_of_nonneg_left high (Int.mul_nonneg hK hK)) factor
  have eq : k*k*(P*P*R) = P*(P*(k*k*R)) := by ac_rfl
  rw [Int.mul_neg,eq] at lo
  rw [eq] at hi
  constructor
  · apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_neg]
    omega
  · exact Int.le_of_mul_le_mul_left hi hp

end Minc
