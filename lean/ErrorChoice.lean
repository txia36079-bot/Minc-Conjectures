import Std

namespace Minc.Raw

/-- Round up the cubic error in units of P. The lower scale bound absorbs
the extra unit, and the cubic and quintic assumptions control both budgets. -/
theorem error_choice (P k e : Int) (hp : 0 < P) (hk : 0 < k) (he : 0 < e)
    (floor : P*P ≤ k*(e*e)) (cube : (10:Int)^50*k*e^3 ≤ P^3)
    (fifth : (10:Int)^50*k^2*e^5 ≤ P^5) :
    ∃ E : Int, 0 ≤ E ∧ (10:Int)^25*k*e*e*e ≤ P*E ∧
      16*E ≤ P^2 ∧ (10:Int)^20*k*E*e*e ≤ P^4 := by
  let C := (10:Int)^25
  let T := C*k*e*e*e
  let E := T/P+1
  have cpos : 0 < C := by decide
  have tp : 0 < T := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos cpos hk) he) he) he
  have scale : P ≤ T := by
    have p1 : P ≤ P*P := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ P by omega) (Int.le_of_lt hp)
      rwa [Int.mul_one] at this
    have kc := Int.mul_le_mul_of_nonneg_right (show 1 ≤ C*e from Int.mul_pos cpos he)
      (Int.le_of_lt (Int.mul_pos hk (Int.mul_pos he he)))
    rw [Int.one_mul] at kc
    apply Int.le_trans (Int.le_trans p1 floor)
    apply Int.le_trans kc
    unfold T
    rw [show C*e*(k*(e*e)) = C*k*e*e*e by ac_rfl]
    exact Int.le_refl _
  have hm := Int.ediv_add_emod T P
  have hn := Int.emod_nonneg T (Int.ne_of_gt hp)
  have hl := Int.emod_lt_of_pos T hp
  have round : T ≤ P*E ∧ P*E ≤ 2*T := by
    unfold E
    rw [Int.mul_add, Int.mul_one]
    omega
  have ep : 0 ≤ E := Int.add_nonneg (Int.ediv_nonneg (Int.le_of_lt tp)
    (Int.le_of_lt hp)) (by decide)
  refine ⟨E, ep, round.1, ?_, ?_⟩
  · apply Int.le_of_mul_le_mul_left _ hp
    calc
      P*(16*E) = 16*(P*E) := by ac_rfl
      _ ≤ 16*(2*T) := Int.mul_le_mul_of_nonneg_left round.2 (by decide)
      _ = (16*2*C)*(k*e^3) := by
        unfold T
        rw [show e^3 = e*e*e by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]]
        ac_rfl
      _ ≤ (10:Int)^50*(k*e^3) := Int.mul_le_mul_of_nonneg_right (by decide)
        (Int.le_of_lt (Int.mul_pos hk (Int.pow_pos he)))
      _ = (10:Int)^50*k*e^3 := by ac_rfl
      _ ≤ P^3 := cube
      _ = P*P^2 := by rw [Int.pow_succ, Int.mul_comm]
  · apply Int.le_of_mul_le_mul_left _ hp
    calc
      P*((10:Int)^20*k*E*e*e) = ((10:Int)^20*k*e*e)*(P*E) := by ac_rfl
      _ ≤ ((10:Int)^20*k*e*e)*(2*T) := Int.mul_le_mul_of_nonneg_left round.2
        (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) hk) he) he))
      _ = ((10:Int)^20*2*C)*(k^2*e^5) := by
        unfold T
        rw [show k^2 = k*k by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul],
          show e^5 = e*e*e*e*e by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]]
        ac_rfl
      _ ≤ (10:Int)^50*(k^2*e^5) := Int.mul_le_mul_of_nonneg_right (by decide)
        (Int.le_of_lt (Int.mul_pos (Int.pow_pos hk) (Int.pow_pos he)))
      _ = (10:Int)^50*k^2*e^5 := by ac_rfl
      _ ≤ P^5 := fifth
      _ = P*P^4 := by rw [Int.pow_succ, Int.mul_comm]

end Minc.Raw
