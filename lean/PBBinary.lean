import PBRepresentation
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Minc.PB
open Finset

def toC (a : GI) : ℂ := ⟨a.re,a.im⟩

theorem toC_add (a b : GI) : toC (a+b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC,GI.add_re,GI.add_im]

theorem toC_mul (a b : GI) : toC (a*b) = toC a * toC b := by
  apply Complex.ext <;> simp [toC,GI.mul_re,GI.mul_im]

theorem toC_real (x : ℤ) : toC (GI.real x) = (x:ℂ) := by
  apply Complex.ext <;> simp [toC]

theorem toC_cross (a b : GI) : (GI.cross a b:ℝ) = (toC a * star (toC b)).im := by
  simp [GI.cross,GI.mul_im,toC,Complex.star_def]

private theorem bin_step (m : ℕ) (F : ℕ → ℕ) (z : ℂ) :
    ∑ j ∈ range (m+1+1), ((m+1).choose j:ℂ)*F j*z^j =
      z*(∑ j ∈ range (m+1), (m.choose j:ℂ)*F (j+1)*z^j) +
        ∑ j ∈ range (m+1), (m.choose j:ℂ)*F j*z^j := by
  rw [sum_range_succ',mul_sum]
  have eq : ∑ j ∈ range (m+1), (m.choose j:ℂ)*F j*z^j =
      (∑ j ∈ range (m+1), (m.choose (j+1):ℂ)*F (j+1)*z^(j+1)) + F 0 := by
    have t := sum_range_succ' (fun j => (m.choose j:ℂ)*F j*z^j) (m+1)
    rw [sum_range_succ] at t
    simpa using t
  rw [eq,← add_assoc,← sum_add_distrib]
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
  ring

theorem binary_eval (m : ℕ) (F : ℕ → ℕ) (X : GI) (Y : ℤ) (hY : 0 < Y) :
    toC (Stable.binary m F X (GI.real Y)) =
      (Y:ℂ)^m * ∑ j ∈ range (m+1), (m.choose j:ℂ)*F j*(toC X/Y)^j := by
  induction m generalizing F with
  | zero => simp [Stable.binary,toC_real]
  | succ m ih =>
    rw [Stable.binary,toC_add,toC_mul,toC_mul,toC_real,ih,ih,bin_step,pow_succ]
    have ne : (Y:ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    rw [mul_add,← mul_assoc ((Y:ℂ)^m * Y),mul_assoc ((Y:ℂ)^m) (Y:ℂ) (toC X/Y),
      mul_div_cancel₀ _ ne]
    ring
end Minc.PB
