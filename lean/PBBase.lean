import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Minc.PB

def law : List ℝ → ℤ → ℝ
  | [], j => if j = 0 then 1 else 0
  | p::ps, j => (1-p)*law ps j + p*law ps (j-1)

def valid (ps : List ℝ) := ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1

def mean (ps : List ℝ) := ps.sum
def variance (ps : List ℝ) := (ps.map fun p => p*(1-p)).sum

theorem tail {p : ℝ} {ps : List ℝ} (h : valid (p::ps)) : valid ps :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem nonneg {ps : List ℝ} (h : valid ps) (j : ℤ) : 0 ≤ law ps j := by
  induction ps generalizing j with
  | nil => simp only [law]; split <;> simp
  | cons p ps ih =>
    have a := h p List.mem_cons_self
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr a.2) (ih (tail h) _))
      (mul_nonneg a.1 (ih (tail h) _))
end Minc.PB
