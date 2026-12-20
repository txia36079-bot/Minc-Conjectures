import PBBase
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Minc.PB

theorem law_zero (ps : List ℝ) (j : ℤ) (h : j < 0 ∨ (ps.length:ℤ) < j) :
    law ps j = 0 := by
  induction ps generalizing j with
  | nil => rw [law,if_neg (by simp at h; omega)]
  | cons p ps ih =>
    simp only [List.length_cons] at h
    rw [law,ih j (by omega),ih (j-1) (by omega)]
    ring

theorem law_sum_cons (p : ℝ) (ps : List ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range ((p::ps).length+1), law (p::ps) j * f j =
      (1-p)*(∑ j ∈ Finset.range (ps.length+1), law ps j * f j) +
      p*(∑ j ∈ Finset.range (ps.length+1), law ps j * f (j+1)) := by
  simp only [List.length_cons,law,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  congr 2
  · rw [Finset.sum_range_succ,law_zero ps (↑(ps.length+1)) (by omega),zero_mul,add_zero]
  · rw [Finset.sum_range_succ',law_zero ps (↑(0:ℕ)-1) (by omega),zero_mul,add_zero]
    simp

theorem law_mass (ps : List ℝ) :
    ∑ j ∈ Finset.range (ps.length+1), law ps j = 1 := by
  induction ps with
  | nil => simp [law]
  | cons p ps ih =>
    have h := law_sum_cons p ps (fun _ => 1)
    simp only [mul_one,ih] at h
    rw [h]; ring

theorem law_moment (ps : List ℝ) (k : ℝ) :
    ∑ j ∈ Finset.range (ps.length+1), law ps j * ((j:ℝ)-k)^2 =
      variance ps + (mean ps - k)^2 := by
  induction ps generalizing k with
  | nil => simp [law,mean,variance]
  | cons p ps ih =>
    rw [law_sum_cons p ps (fun j => ((j:ℝ)-k)^2)]
    simp only [Nat.cast_add,Nat.cast_one,show ∀ j : ℝ, j+1-k = j-(k-1) by intro j;ring,ih]
    simp only [variance,mean,List.map_cons,List.sum_cons]
    ring
end Minc.PB
