import Std

namespace Minc

private theorem first_scale (k P : Int) (hp : 0 < P) (N : Nat)
    (top : P*P ≤ k*((N:Int)*N)) :
    ∃ e : Int, 0 < e ∧ P*P ≤ k*(e*e) ∧ k*((e-1)*(e-1)) < P*P := by
  induction N with
  | zero =>
    have := Int.mul_pos hp hp
    simp at top
    omega
  | succ N ih =>
    by_cases h : P*P ≤ k*((N:Int)*N)
    · exact ih h
    refine ⟨(N.succ : Int),by omega,top,?_⟩
    rw [show (N.succ : Int)-1 = (N:Int) by omega]
    omega

/-- Choose the first integer whose square reaches the required floor.
Rounding up increases the squared scale by at most a factor of four. -/
theorem floor_scale (k P : Int) (hk : 0 < k) (hp : 0 < P) (hle : k ≤ P) :
    ∃ e : Int, 0 < e ∧ P*P ≤ k*(e*e) ∧ k*(e*e) ≤ 4*(P*P) := by
  have pp := Int.mul_pos hp hp
  have top : P*P ≤ k*((P.toNat:Int)*P.toNat) := by
    rw [Int.toNat_of_nonneg (Int.le_of_lt hp)]
    simpa only [Int.one_mul] using
      Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.le_of_lt pp)
  obtain ⟨e,he,lower,prev⟩ := first_scale k P hp _ top
  refine ⟨e,he,lower,?_⟩
  by_cases one : e = 1
  · have p2 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ P by omega) (Int.le_of_lt hp)
    rw [Int.mul_one] at p2
    rw [one,Int.one_mul,Int.mul_one]
    omega
  have dbl : e ≤ 2*(e-1) := by omega
  have sq := Int.mul_le_mul dbl dbl (Int.le_of_lt he) (by omega)
  have h := Int.mul_le_mul_of_nonneg_left sq (Int.le_of_lt hk)
  rw [show 2*(e-1)*(2*(e-1)) = 4*((e-1)*(e-1)) by
    rw [show (4:Int) = 2*2 by decide]; ac_rfl, Int.mul_left_comm k 4] at h
  omega

end Minc
