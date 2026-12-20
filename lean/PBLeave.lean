import PBBase
import Mathlib.Algebra.BigOperators.Fin

namespace Minc.PB

theorem law_perm {ps qs : List ℝ} (h : ps.Perm qs) (k : ℤ) :
    law ps k = law qs k := by
  induction h generalizing k with
  | nil => rfl
  | cons p _ ih => simp only [law, ih]
  | swap p q ps => simp only [law]; ring
  | trans _ _ ih ig => exact (ih k).trans (ig k)

def success (ps : List ℝ) (k : ℤ) (i : Fin ps.length) : ℝ :=
  ps[i] * law (ps.eraseIdx i) (k-1)

theorem valid_eraseIdx {ps : List ℝ} (h : valid ps) (i : ℕ) :
    valid (ps.eraseIdx i) :=
  fun p hp => h p (List.mem_of_mem_eraseIdx hp)

theorem law_leave (ps : List ℝ) (k : ℤ) (i : Fin ps.length) :
    law ps k = (1-ps[i])*law (ps.eraseIdx i) k + success ps k i := by
  exact (law_perm (List.getElem_cons_eraseIdx_perm i.isLt) k).symm

theorem sum_success (ps : List ℝ) (k : ℤ) :
    ∑ i : Fin ps.length, success ps k i = (k:ℝ)*law ps k := by
  induction ps generalizing k with
  | nil => by_cases h : k = 0 <;> simp [law,h]
  | cons p ps ih =>
    have step (i : Fin ps.length) :
        success (p::ps) k i.succ =
          (1-p)*success ps k i + p*success ps (k-1) i := by
      unfold success
      change ps[i] * law ((p::ps).eraseIdx (i.val+1)) (k-1) = _
      rw [List.eraseIdx_cons_succ,law]
      ring
    change (∑ i : Fin (ps.length+1), success (p::ps) k i) = _
    rw [Fin.sum_univ_succ]
    simp only [step,Finset.sum_add_distrib,← Finset.mul_sum,ih,law]
    change p*law ps (k-1) + _ = _
    push_cast
    ring

end Minc.PB
