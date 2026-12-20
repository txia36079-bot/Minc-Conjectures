import EnergyBudget

namespace Minc.Raw

private theorem budget_factor (P k e r E : Int) :
    128*globalBudget P k e r E (k*k*E)*testBudget k e =
      (k*k*(k*k))*(820224000000*((k*r*e)*(k*r*e) +
        (2*r+400000*e)*(P*k*e*e) + (2*(k*E*e*e)+2*(k*E*e*e)))) := by
  unfold globalBudget testBudget
  rw [show (820224000000:Int) = 128*6408000000 by decide]
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.add_mul,Int.mul_add]
  ac_rfl

/-- After removing k⁴ the three budget contributions are controlled
by the square of kre, the cubic ke³, and the residual scale kEe². -/
theorem product_budget (P k e r E : Int) (hp : 0 < P) (hk : 0 < k)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hE : 0 ≤ E) (le : r ≤ e)
    (small : 10^20*k*r*e ≤ P^2) (cube : 10^50*k*e^3 ≤ P^3)
    (err : 10^20*k*E*e*e ≤ P^4) :
    128*globalBudget P k e r E (k*k*E)*testBudget k e ≤ (k^2*P^2)^2 := by
  have kp := Int.le_of_lt hk
  have pp := Int.le_of_lt hp
  have kre := Int.mul_nonneg (Int.mul_nonneg kp hr) he
  have ke3 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg kp he) he) he
  have pke := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg pp kp) he) he
  have kEe := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg kp hE) he) he
  have k4 := Int.mul_nonneg (Int.mul_nonneg kp kp) (Int.mul_nonneg kp kp)
  have r2 := Int.mul_nonneg kre kre
  have e3 := Int.mul_nonneg pp ke3
  have sq := Int.mul_self_le_mul_self
    (show 0 ≤ 10^20*k*r*e by
      rw [show (10:Int)^20*k*r*e = 10^20*(k*r*e) by ac_rfl]
      exact Int.mul_nonneg (by decide) kre) small
  have lim := Int.mul_le_mul_of_nonneg_left cube pp
  have term := Int.mul_le_mul_of_nonneg_right (show 2*r+400000*e ≤ 400002*e by omega) pke
  rw [show 400002*e*(P*k*e*e) = 400002*(P*(k*e*e*e)) by ac_rfl] at term
  rw [show (10:Int)^20*k*r*e*(10^20*k*r*e) = (10^20*10^20)*((k*r*e)*(k*r*e)) by ac_rfl,
    show P^2*P^2 = P^4 by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl] at sq
  rw [show P*(10^50*k*e^3) = 10^50*(P*(k*e*e*e)) by
    rw [show e^3 = e*e*e by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]]; ac_rfl,
    show P*P^3 = P^4 by rw [Int.mul_comm, ← Int.pow_succ]] at lim
  rw [show (10:Int)^20*k*E*e*e = 10^20*(k*E*e*e) by ac_rfl] at err
  rw [budget_factor,show (k^2*P^2)^2 = (k*k*(k*k))*P^4 by
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl]
  apply Int.mul_le_mul_of_nonneg_left _ k4
  rw [show (10:Int)^20*10^20 = 10000000000000000000000000000000000000000 by decide] at sq
  rw [show (10:Int)^50 = 100000000000000000000000000000000000000000000000000 by decide] at lim
  rw [show (10:Int)^20 = 100000000000000000000 by decide] at err
  omega

end Minc.Raw
