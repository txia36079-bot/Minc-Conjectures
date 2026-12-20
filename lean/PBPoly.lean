import PBRepresentation
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Complex.Basic

namespace Minc.PB
open Polynomial

noncomputable def gen (m : ℕ) (F : ℕ → ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (m+1), monomial j ((m.choose j : ℂ)*F j)

theorem gen_coeff (m : ℕ) (F : ℕ → ℕ) (j : ℕ) :
    (gen m F).coeff j = (m.choose j : ℂ)*F j := by
  rw [gen, finset_sum_coeff, Finset.sum_eq_single j]
  · rw [coeff_monomial, if_pos rfl]
  · intro i _ ne
    rw [coeff_monomial, if_neg ne]
  · intro out
    rw [Finset.mem_range] at out
    rw [coeff_monomial,if_pos rfl,Nat.choose_eq_zero_of_lt (by omega : m < j),
      Nat.cast_zero,zero_mul]

theorem gen_derivative (m : ℕ) (F : ℕ → ℕ) :
    (gen (m+1) F).derivative = C ((m:ℂ)+1)*gen m (fun i => F (i+1)) := by
  apply Polynomial.ext
  intro j
  rw [coeff_derivative, gen_coeff, coeff_C_mul, gen_coeff]
  have h := congrArg (fun t : ℕ => (t:ℂ)) (Nat.succ_mul_choose_eq m j)
  simp only [Nat.cast_mul,Nat.cast_succ] at h
  rw [mul_right_comm, ← h, mul_assoc]

theorem gen_eval (m : ℕ) (F : ℕ → ℕ) (z : ℂ) :
    (gen m F).eval z =
      ∑ j ∈ Finset.range (m+1), (m.choose j : ℂ)*F j*z^j := by
  simp only [gen,eval_finset_sum,eval_monomial]
end Minc.PB
