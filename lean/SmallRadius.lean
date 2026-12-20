import Radius
namespace Minc

theorem small_radius_width (M D W : Nat) (_hM : 1 ≤ M) (_hD : 1000 ≤ D) (_hW : 1000 ≤ W) :
    let N := 8000000*(M+1)
    ∃ C : Nat, 500000000000000 ≤ C ∧ 4*W ≤ C ∧ ∀ P e : Int, 0 < P → 0 < e → P ≤ e*e →
      (C:Int)*e ≤ P → ∃ L : Nat, 0 < L ∧ 10^17*e*e ≤ P*L ∧
      (D:Int)*(2*(6*(L:Int)*N)+L) ≤ e := by
  intro N
  let K : Int := (D:Int)*(2*(6*(N:Int))+1)
  let C := (K * (2*10^17)).toNat + 500000000000000 + 4*W
  have cap : K*(2*10^17) ≤ (C:Int) := by unfold C; omega
  have kn : 0 ≤ K := Int.mul_nonneg (Int.ofNat_nonneg D) (by omega)
  refine ⟨C, by unfold C; omega, by unfold C; omega, ?_⟩
  intro P e hp he pe width
  obtain ⟨L,hl,hlo,hup⟩ := choose_radius P e hp pe
  refine ⟨L,hl,hlo,?_⟩
  have eq : K*L=(D:Int)*(2*(6*(L:Int)*N)+L) := by
    unfold K
    simp only [Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_one,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  apply Int.le_of_mul_le_mul_left _ hp
  rw [← eq,Int.mul_left_comm P K]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left hup kn)
  rw [← Int.mul_assoc K,← Int.mul_assoc K]
  exact Int.mul_le_mul_of_nonneg_right
    (Int.le_trans (Int.mul_le_mul_of_nonneg_right cap (Int.le_of_lt he)) width) (Int.le_of_lt he)

theorem small_radius (M D : Nat) (_hM : 1 ≤ M) (_hD : 1000 ≤ D) :
    let N := 8000000*(M+1)
    ∃ C : Nat, 500000000000000 ≤ C ∧ ∀ P e : Int, 0 < P → 0 < e → P ≤ e*e →
      (C:Int)*e ≤ P → ∃ L : Nat, 0 < L ∧ 10^17*e*e ≤ P*L ∧
      (D:Int)*(2*(6*(L:Int)*N)+L) ≤ e := by
  obtain ⟨C,hC,_,h⟩ := small_radius_width M D 1000 _hM _hD (by decide)
  exact ⟨C,hC,h⟩

end Minc
