import Std

namespace Minc

/-- Absorb the term linear in the band width and use the lower bound on
the first minor to convert the resulting estimate to an entry bound. -/
theorem entry_scalar (P k m c T a : Int)
    (hp : 0 < P) (hk : 0 < k) (hc : 0 < c) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (width : 1000*m ≤ P) (lower : P ≤ 2*k*c)
    (upper : P*T ≤ 36*c*m*m)
    (err : -(21*m*c*(c*a+3*m)) ≤ P*(T-c*(c*a))) :
    P*(c*a) ≤ 200*m*m ∧ P*P*a ≤ 400*k*m*m := by
  have bound : P*(c*a) ≤ 200*m*m := by
    have h : P*(c*a) ≤ 99*(m*m) + 21*m*(c*a) := by
      apply Int.le_of_mul_le_mul_left _ hc
      rw [Int.mul_sub,Int.mul_add] at err
      rw [show 21*m*c*(3*m) = 63*(c*(m*m)) by
          rw [show (63:Int) = 21*3 by decide]; ac_rfl,
        show 21*m*c*(c*a) = c*(21*m*(c*a)) by ac_rfl,
        show P*(c*(c*a)) = c*(P*(c*a)) by ac_rfl] at err
      rw [show 36*c*m*m = 36*(c*(m*m)) by ac_rfl] at upper
      rw [Int.mul_add,Int.mul_left_comm c 99]
      omega
    have z := Int.mul_le_mul_of_nonneg_right (show 2*(21*m) ≤ P by omega)
      (Int.mul_nonneg (Int.le_of_lt hc) ha)
    rw [Int.mul_assoc 2] at z
    have mm := Int.mul_nonneg hm hm
    rw [Int.mul_assoc 200]
    omega
  refine ⟨bound, ?_⟩
  calc
    P*P*a = P*(P*a) := Int.mul_assoc _ _ _
    _ ≤ 2*k*c*(P*a) := Int.mul_le_mul_of_nonneg_right lower
      (Int.mul_nonneg (Int.le_of_lt hp) ha)
    _ = 2*k*(P*(c*a)) := by ac_rfl
    _ ≤ 2*k*(200*m*m) := Int.mul_le_mul_of_nonneg_left bound (by omega)
    _ = 400*k*m*m := by rw [show (400:Int) = 2*200 by decide]; ac_rfl

end Minc
