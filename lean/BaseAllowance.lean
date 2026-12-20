import RawControl

namespace Minc.Raw

/-- Absorb the maximum-entry term into the common cubic error scale. -/
theorem base_allowance (P k e l : Int) (_hp : 0 < P) (hk : 0 < k)
    (he : 0 ≤ e) (_hl : 0 ≤ l)
    (cap : P*P*l ≤ 400*k*(100*e)*(100*e)) :
    baseError P k e l ≤ 10^25*k*e*e*e := by
  let X := k*e*e*e
  have nx : 0 ≤ X := Int.mul_nonneg
    (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hk) he) he) he
  have mass : 100*P*P*(1000*e)*(2*l) ≤ 800000000000*X := by
    calc
      _ = (100*1000*2*e)*(P*P*l) := by ac_rfl
      _ ≤ (100*1000*2*e)*(400*k*(100*e)*(100*e)) :=
        Int.mul_le_mul_of_nonneg_left cap (Int.mul_nonneg (by decide) he)
      _ = 800000000000*X := by
        rw [show (800000000000 : Int) = 100*1000*2*400*100*100 by decide]
        unfold X
        ac_rfl
  have terms : baseError P k e l =
      (10000000000*1000*1000*80000)*X + 100*P*P*(1000*e)*(2*l) +
      (64*1000*1000*2000)*X + (64*1000*1000*80000)*X + (400040*1000*1000*80000)*X := by
    unfold baseError allowance X
    rw [Int.mul_add]
    ac_rfl
  rw [terms,show (10:Int)^25*k*e*e*e = 10000000000000000000000000*X by
    rw [show (10:Int)^25 = 10000000000000000000000000 by decide]; unfold X; ac_rfl]
  omega

end Minc.Raw
