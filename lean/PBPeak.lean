import PBBase
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Minc.PB
open Finset

private theorem window (V : ℝ) (hV : 1 ≤ V) :
    ∃ m : ℕ, 2*V ≤ (m:ℝ)^2 ∧ (m:ℝ)^2 ≤ 6*V := by
  have ex : ∃ m : ℕ, 2*V ≤ (m:ℝ)^2 := by
    obtain ⟨m,h⟩ := exists_nat_gt (2*V)
    exact ⟨m,by nlinarith⟩
  let m := Nat.find ex
  have ml : 2*V ≤ (m:ℝ)^2 := Nat.find_spec ex
  refine ⟨m,ml,?_⟩
  have pos : 0 < m := by
    by_contra h
    rw [show m = 0 by omega, Nat.cast_zero] at ml
    linarith
  have sm : ((m-1:ℕ):ℝ)^2 < 2*V := lt_of_not_ge (Nat.find_min ex (show m-1 < m by omega))
  rw [Nat.cast_sub pos,Nat.cast_one] at sm
  nlinarith [sq_nonneg ((m:ℝ)-2)]

private theorem count_window (n k m : ℕ) :
    ((range n).filter fun j => k < j+m ∧ j < k+m).card ≤ 2*m := by
  rw [← card_range (2*m)]
  apply card_le_card_of_injOn (fun j => j+m-k)
  · intro j hj
    obtain ⟨_,h,g⟩ := mem_filter.mp hj
    rw [mem_range]
    omega
  · intro i hi j hj eq
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    dsimp at eq
    omega

/-- A window about a mode captures at least half of the mass. -/
theorem peak (f : ℕ → ℝ) (n k : ℕ) (V : ℝ)
    (hf : ∀ j, 0 ≤ f j) (mode : ∀ j, f j ≤ f k)
    (mass : ∑ j ∈ range n, f j = 1)
    (moment : ∑ j ∈ range n, f j*((j:ℝ)-k)^2 ≤ V)
    (hV : 1 ≤ V) : 1 ≤ 1000*V*(f k)^2 := by
  obtain ⟨m,lo,hi⟩ := window V hV
  have pv : 0 < 2*V := by linarith
  have step (j : ℕ) : 2*V*f j ≤ f j*((j:ℝ)-k)^2 +
      (if k < j+m ∧ j < k+m then 2*V*f k else 0) := by
    split
    · exact le_add_of_nonneg_of_le (mul_nonneg (hf _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (mode j) pv.le)
    · rename_i h
      have far : (m:ℝ)^2 ≤ ((j:ℝ)-k)^2 := by
        have nn : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
        rcases (show j+m ≤ k ∨ k+m ≤ j by omega) with g|g
        · have u : (j:ℝ)+m ≤ k := by exact_mod_cast g
          nlinarith
        · have u : (k:ℝ)+m ≤ j := by exact_mod_cast g
          nlinarith
      rw [add_zero,mul_comm (2*V)]
      exact mul_le_mul_of_nonneg_left (lo.trans far) (hf _)
  have h := sum_le_sum (s := range n) (fun j _ => step j)
  rw [← mul_sum,mass,mul_one,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  have count : ((((range n).filter fun j => k < j+m ∧ j < k+m).card):ℝ) ≤ 2*m := by
    exact_mod_cast count_window n k m
  have cap := mul_le_mul_of_nonneg_right count (mul_nonneg pv.le (hf k))
  have lower : 1 ≤ 4*(m:ℝ)*f k := by
    apply le_of_mul_le_mul_left _ pv
    linarith
  have up := mul_le_mul_of_nonneg_right hi (sq_nonneg (f k))
  nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ 1 by exact zero_le_one) lower,
    mul_nonneg (show 0 ≤ V by linarith) (sq_nonneg (f k))]
end Minc.PB
