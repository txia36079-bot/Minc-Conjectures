import Std
namespace Minc

/-- Round the radius up and bound the resulting loss using P ≤ e². -/
theorem choose_radius (P e : Int) (hp : 0 < P) (pe : P ≤ e*e) :
    ∃ L : Nat, 0 < L ∧ 10^17*e*e ≤ P*L ∧ P*L ≤ 2*10^17*e*e := by
  let N := 10^17*e*e
  have h : P ≤ N := by
    have hsq : 0 ≤ e*e := by omega
    have le := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ 10^17 by decide) hsq
    rw [Int.one_mul,← Int.mul_assoc] at le
    exact Int.le_trans pe le
  have rem := Int.emod_add_ediv N P
  have lo := Int.emod_nonneg N (show P ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos N hp
  have pos : 0 < N/P+1 := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hp)
    rw [Int.mul_zero, Int.mul_add, Int.mul_one]
    omega
  refine ⟨(N/P+1).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (Int.le_of_lt pos),Int.mul_add,Int.mul_one,
    Int.mul_assoc 2,Int.mul_assoc 2]
  change N ≤ P*(N/P)+P ∧ P*(N/P)+P ≤ 2*N
  omega

theorem radius (P k e m : Int) (hp : 0 < P) (hk : 0 < k) (he : 0 < e) (hm : 0 < m)
    (pe : P ≤ e*e) (mass : P*P*m ≤ 400*k*(100*e)*(100*e))
    (cube : 10^50*k*e^3 ≤ P^3) (fifth : 10^50*k^2*e^5 ≤ P^5) :
    ∃ L : Nat, 0 < L ∧ 10^17*e*e ≤ P*L ∧ 120*(L:Int)*m ≤ e ∧
      10^20*k*(120*(L:Int)*m)*e ≤ P^2 := by
  obtain ⟨L,hl,hlo,hup⟩ := choose_radius P e hp pe
  refine ⟨L,hl,hlo,?_⟩
  have p3 : 0 < P^3 := Int.pow_pos hp
  have e0 := Int.le_of_lt he
  have k0 := Int.le_of_lt hk
  let C : Int := 120*2*10^17*400*100*100
  have bound : P^3*(120*(L:Int)*m) ≤ C*k*e^3*e := by
    calc
      _ = 120*(P*L*(P*P*m)) := by
        simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
        ac_rfl
      _ ≤ 120*(2*10^17*e*e*(400*k*(100*e)*(100*e))) :=
        Int.mul_le_mul_of_nonneg_left
          (Int.mul_le_mul hup mass (Int.le_of_lt (Int.mul_pos (Int.mul_pos hp hp) hm))
            (Int.le_trans (Int.mul_nonneg (Int.le_of_lt hp) (Int.ofNat_nonneg L)) hup))
          (by decide)
      _ = _ := by
        unfold C
        rw [show e^3 = e*e*e by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]]
        ac_rfl
  constructor
  · apply Int.le_of_mul_le_mul_left _ p3
    apply Int.le_trans bound
    apply Int.mul_le_mul_of_nonneg_right _ e0
    apply Int.le_trans _ cube
    exact Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_right (show C ≤ 10^50 by unfold C; decide) k0)
      (Int.le_of_lt (Int.pow_pos he))
  · apply Int.le_of_mul_le_mul_left _ p3
    calc
      _ = 10^20*k*e*(P^3*(120*(L:Int)*m)) := by ac_rfl
      _ ≤ 10^20*k*e*(C*k*e^3*e) := Int.mul_le_mul_of_nonneg_left bound
        (Int.le_of_lt (Int.mul_pos (Int.mul_pos (by decide) hk) he))
      _ = (10^20*C)*k^2*e^5 := by
        rw [show k^2 = k*k by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul],
          show e^5 = e^3*e*e by rw [Int.pow_succ e 4,Int.pow_succ e 3]]
        ac_rfl
      _ ≤ 10^50*k^2*e^5 := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_right (show (10:Int)^20*C ≤ 10^50 by unfold C; decide)
          (Int.le_of_lt (Int.pow_pos hk))) (Int.le_of_lt (Int.pow_pos he))
      _ ≤ P^5 := fifth
      _ = _ := by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl

end Minc
