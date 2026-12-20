import Std

namespace Minc

private theorem scale_unpow {x y : Int} (hy : 0 < y) (n : Nat)
    (h : x^(n+1) ≤ y^(n+1)) : x ≤ y := by
  apply Int.le_of_not_gt
  intro gt
  have hx := Int.lt_trans hy gt
  have lt (m : Nat) : y^(m+1) < x^(m+1) := by
    induction m with
    | zero => simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using gt
    | succ m ih =>
      rw [Int.pow_succ y (m+1),Int.pow_succ x (m+1)]
      exact Int.lt_trans (Int.mul_lt_mul_of_pos_right ih hy)
        (Int.mul_lt_mul_of_pos_left gt (Int.pow_pos hx))
  exact Int.not_le_of_gt (lt n) h

/-- Use (R+1)² in the fifth-power comparison so that even the lower
bound for b is linear in R after cancelling the positive degree. -/
theorem arbitrary_scale_bound (R k P b : Int) (hr : 0 ≤ R)
    (large : ((R+1)^2)^5*(10^50)^2 ≤ k) (hp : 1 ≤ P) (hb : 0 < b)
    (fifth : P^5 < 10^50*k^2*b^5) (cap : k ≤ P^2) :
    R*P^2 ≤ k*b^2 ∧ R ≤ b := by
  let A := (R+1)^2
  have ha : 0 < A := Int.pow_pos (by omega)
  have hk : 0 < k := Int.lt_of_lt_of_le
    (Int.mul_pos (Int.pow_pos ha) (Int.pow_pos (Int.pow_pos (by decide)))) large
  have sq : P^5*P^5 ≤ (10^50*k^2*b^5)*(10^50*k^2*b^5) :=
    Int.mul_self_le_mul_self (Int.pow_nonneg (by omega)) (Int.le_of_lt fifth)
  have factor (C : Int) :
      A^5*((C*k^2*b^5)*(C*k^2*b^5)) = (A^5*C^2)*(k^2*k^2*(b^5*b^5)) := by
    rw [show C^2=C*C by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]]
    ac_rfl
  have high : A*P^2 ≤ k*b^2 := by
    apply scale_unpow (Int.mul_pos hk (Int.pow_pos hb)) 4
    calc
      _ = A^5*(P^5*P^5) := by
        simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl
      _ ≤ A^5*((10^50*k^2*b^5)*(10^50*k^2*b^5)) :=
        Int.mul_le_mul_of_nonneg_left sq (Int.le_of_lt (Int.pow_pos ha))
      _ = (A^5*(10^50)^2)*(k^2*k^2*(b^5*b^5)) := factor _
      _ ≤ k*(k^2*k^2*(b^5*b^5)) := Int.mul_le_mul_of_nonneg_right large
        (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.pow_pos hk) (Int.pow_pos hk))
          (Int.mul_pos (Int.pow_pos hb) (Int.pow_pos hb))))
      _ = _ := by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl
  have low : R ≤ A := by
    have r := Int.mul_nonneg hr hr
    simp only [A,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.add_mul,Int.mul_add,Int.mul_one]
    omega
  refine ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right low (Int.pow_nonneg (by omega))) high, ?_⟩
  have sqb : A ≤ b^2 := by
    apply Int.le_of_mul_le_mul_left _ hk
    rw [Int.mul_comm k A]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left cap (Int.le_of_lt ha)) high
  have h := scale_unpow (x := R+1) hb 1 sqb
  omega

theorem arbitrary_scale (R : Nat) :
    ∃ K : Nat, 0 < K ∧ ∀ k P b : Int, (K:Int) ≤ k → 1 ≤ P → 0 < b →
      P^5 < 10^50*k^2*b^5 → k ≤ P^2 → (R:Int)*P^2 ≤ k*b^2 ∧ (R:Int) ≤ b := by
  let K := (((R:Int)+1)^2)^5*((10:Int)^50)^2
  have pos : 0 < K := Int.mul_pos (Int.pow_pos (Int.pow_pos (by omega)))
    (Int.pow_pos (Int.pow_pos (by decide)))
  refine ⟨K.toNat,by omega,?_⟩
  intro k P b hk
  rw [Int.toNat_of_nonneg (Int.le_of_lt pos)] at hk
  exact arbitrary_scale_bound R k P b (Int.ofNat_nonneg _) hk

end Minc
