import Std

namespace Minc

private theorem fifth_lt {a b : Int} (ha : 0 < a) (h : a < b) : a^5 < b^5 := by
  have hb := Int.lt_trans ha h
  have step (r : Nat) : a^(r+1) < b^(r+1) := by
    induction r with
    | zero => simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using h
    | succ r ih =>
      rw [Int.pow_succ a (r+1), Int.pow_succ b (r+1)]
      exact Int.lt_trans (Int.mul_lt_mul_of_pos_right ih ha)
        (Int.mul_lt_mul_of_pos_left h (Int.pow_pos hb))
  exact step 4

/-- The fifth-power condition together with the natural lower scale
controls both the width and the cubic error. -/
theorem fifth_small (P k e : Int) (hp : 0 < P) (hk : 0 < k) (he : 0 < e)
    (floor : P*P ≤ k*(e*e)) (large : 10^120 ≤ k)
    (fifth : 10^50*k^2*e^5 ≤ P^5) :
    500000000000000*e ≤ P ∧ 10^50*k*e^3 ≤ P^3 := by
  constructor
  · have a : (500000000000000:Int)^5 ≤ 10^50*k^2 := by
      have sq := Int.mul_self_le_mul_self (show (0:Int) ≤ 10^120 from Int.le_of_lt (Int.pow_pos (by decide))) large
      rw [show k^2 = k*k by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]]
      exact Int.le_trans (show (500000000000000:Int)^5 ≤ 10^50*(10^120*10^120) by decide)
        (Int.mul_le_mul_of_nonneg_left sq (by decide))
    have b := Int.le_trans (Int.mul_le_mul_of_nonneg_right a (Int.le_of_lt (Int.pow_pos he))) fifth
    rw [show (500000000000000:Int)^5*e^5 = (500000000000000*e)^5 by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl] at b
    exact Int.le_of_not_gt (fun bad => Int.not_le.mpr (fifth_lt hp bad) b)
  · apply Int.le_of_mul_le_mul_right _ (Int.mul_pos hp hp)
    calc
      _ ≤ 10^50*k*e^3 * (k*(e*e)) :=
        Int.mul_le_mul_of_nonneg_left floor (Int.le_of_lt
          (Int.mul_pos (Int.mul_pos (by decide) hk) (Int.pow_pos he)))
      _ = 10^50*k^2*e^5 := by
        simp only [Int.pow_succ k, Int.pow_succ e, Int.pow_zero, Int.one_mul]; ac_rfl
      _ ≤ P^5 := fifth
      _ = P^3*(P*P) := by rw [Int.pow_succ P 4, Int.pow_succ P 3, Int.mul_assoc]

end Minc
