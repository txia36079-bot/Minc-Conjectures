import Std
namespace Minc

private theorem extreme_unpow (n : Nat) (x y : Int) (hy : 0 < y)
    (h : x^(n+1) ≤ y^(n+1)) : x ≤ y := by
  apply Int.le_of_not_gt
  intro lt
  have hx := Int.lt_trans hy lt
  have power (r : Nat) : y^(r+1) < x^(r+1) := by
    induction r with
    | zero => simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using lt
    | succ r ih =>
      rw [Int.pow_succ y (r+1),Int.pow_succ x (r+1)]
      exact Int.lt_trans (Int.mul_lt_mul_of_pos_right ih hy)
        (Int.mul_lt_mul_of_pos_left lt (Int.pow_pos hx))
  exact Int.not_le.mpr (power n) h

private theorem extreme_pow_mul (x y : Int) (n : Nat) :
    (x*y)^n = x^n*y^n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ x,Int.pow_succ y,ih]
    ac_rfl

set_option maxRecDepth 4096 in
theorem extreme_scale (k P b : Int) (hk : 0 < k) (hp : 0 < P) (hb : 0 < b)
    (large : 10^200 ≤ k) (fifth : P^5 < 10^50*k^2*b^5) :
    16*P ≤ k*b ∧ 10^12*P^2 ≤ k*b^2 := by
  have coeff : ((10:Int)^12)^5 * (10^50)^2 ≤ k :=
    Int.le_trans (show ((10:Int)^12)^5 * (10^50)^2 ≤ 10^200 by decide) large
  have square : 10^12*P^2 ≤ k*b^2 := by
    apply extreme_unpow 4 _ _ (Int.mul_pos hk (Int.pow_pos hb))
    have sq : (P^5)^2 ≤ (10^50*k^2*b^5)^2 := by
      rw [show ∀ a : Int, a^2 = a*a by intro a; simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]]
      rw [show (10^50*k^2*b^5)^2 = (10^50*k^2*b^5)*(10^50*k^2*b^5) by
        rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]]
      exact Int.mul_self_le_mul_self (Int.le_of_lt (Int.pow_pos hp)) (Int.le_of_lt fifth)
    calc
      _ = (10^12)^5 * (P^5)^2 := by
        rw [extreme_pow_mul]
        apply congrArg (Int.mul ((10^12)^5))
        simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl
      _ ≤ (10^12)^5 * (10^50*k^2*b^5)^2 :=
        Int.mul_le_mul_of_nonneg_left sq (Int.le_of_lt (Int.pow_pos (Int.pow_pos (by decide))))
      _ = ((10^12)^5*(10^50)^2) * ((k^2)^2 * (b^5)^2) := by
        rw [extreme_pow_mul _ _ 2,extreme_pow_mul _ _ 2]; ac_rfl
      _ ≤ k*((k^2)^2 * (b^5)^2) :=
        Int.mul_le_mul_of_nonneg_right coeff (Int.le_of_lt (Int.mul_pos
          (Int.pow_pos (Int.pow_pos hk)) (Int.pow_pos (Int.pow_pos hb))))
      _ = (k*b^2)^5 := by
        simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl
  refine ⟨?_, square⟩
  apply extreme_unpow 1 _ _ (Int.mul_pos hk hb)
  rw [extreme_pow_mul,extreme_pow_mul k b]
  apply Int.le_trans _ (Int.le_trans square _)
  · exact Int.mul_le_mul_of_nonneg_right (by decide) (Int.le_of_lt (Int.pow_pos hp))
  · apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt (Int.pow_pos hb))
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.le_of_lt hk)
    simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_one] using h

end Minc
