import Std
namespace Minc

set_option maxRecDepth 4096 in
/-- The degree lower bound absorbs all constants once the fifth-power
comparison is squared. -/
theorem floor_fifth (P k e : Int) (hp : 0 < P) (hk : 0 < k) (he : 0 < e)
    (large : 10^120 ≤ k) (cap : k*(e*e) ≤ 4*(P*P)) :
    10^50*k^2*e^5 ≤ P^5 := by
  have pow5 {x y : Int} (hx : 0 < x) (le : x ≤ y) : x^5 ≤ y^5 := by
    have a := Int.le_of_lt hx
    have b := Int.le_trans a le
    have s := Int.mul_self_le_mul_self a le
    have t := Int.mul_self_le_mul_self (Int.mul_nonneg a a) s
    have m := Int.mul_le_mul t le a (Int.mul_nonneg (Int.mul_nonneg b b) (Int.mul_nonneg b b))
    simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc] using m
  have estimate := pow5 (Int.mul_pos hk (Int.mul_pos he he)) cap
  have const : (10:Int)^50*10^50*(4^5) ≤ k :=
    Int.le_trans (show (10:Int)^50*10^50*(4^5) ≤ 10^120 by exact of_decide_eq_true rfl) large
  have sq : (10^50*k^2*e^5)*(10^50*k^2*e^5) ≤ P^5*P^5 := by
    apply Int.le_of_mul_le_mul_left _ hk
    calc
      _ = (10^50*10^50)*(k*(e*e))^5 := by
        generalize (10:Int)^50 = N
        simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
        ac_rfl
      _ ≤ (10^50*10^50)*(4*(P*P))^5 :=
        Int.mul_le_mul_of_nonneg_left estimate (by decide)
      _ = (10^50*10^50*4^5)*(P^5*P^5) := by
        rw [show (4*(P*P))^5 = (4:Int)^5*(P^5*P^5) by
          simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl]
        ac_rfl
      _ ≤ _ := Int.mul_le_mul_of_nonneg_right const
        (Int.le_of_lt (Int.mul_pos (Int.pow_pos hp) (Int.pow_pos hp)))
  apply Int.le_of_not_gt
  intro bad
  have p : 0 < P^5 := Int.pow_pos hp
  have x := Int.mul_lt_mul_of_pos_left bad (Int.lt_trans p bad)
  have y := Int.mul_lt_mul_of_pos_right bad p
  omega

end Minc
