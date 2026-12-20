import PBLeave
import PBConcave
import PBLocal
import Mathlib.Tactic.FieldSimp

namespace Minc.PB

noncomputable def cond (ps : List ℝ) (k : ℤ) (i : Fin ps.length) := success ps k i / law ps k

theorem sum_cond (ps : List ℝ) (k : ℤ) (hk : 0 < law ps k) :
    ∑ i, cond ps k i = (k : ℝ) := by
  unfold cond
  simp only [div_eq_mul_inv,← Finset.sum_mul,sum_success,mul_assoc,mul_inv_cancel₀ hk.ne',mul_one]

variable {ps : List ℝ}

theorem cond_range (h : valid ps) (k : ℤ) (hk : 0 < law ps k) (i : Fin ps.length) :
    0 ≤ cond ps k i ∧ cond ps k i ≤ 1 := by
  have p := h ps[i] (List.getElem_mem _)
  have g := valid_eraseIdx h i
  refine ⟨div_nonneg (mul_nonneg p.1 (nonneg g _)) hk.le,(div_le_one hk).mpr ?_⟩
  exact (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr p.2) (nonneg g k))).trans_eq
    (law_leave ps k i).symm

theorem cond_mono (h : valid ps) (k : ℤ) (hp : 0 < law ps (k-1)) (hk : 0 < law ps k)
    (i : Fin ps.length) : cond ps (k-1) i ≤ cond ps k i := by
  have p := h ps[i] (List.getElem_mem _)
  have g := concave (valid_eraseIdx h i) (k-1) (k-1) (le_refl _)
  rw [sub_add_cancel] at g
  apply (div_le_div_iff₀ hp hk).mpr
  rw [law_leave ps k i,law_leave ps (k-1) i]
  unfold success
  linarith only [mul_le_mul_of_nonneg_left g (mul_nonneg p.1 (sub_nonneg.mpr p.2))]

theorem cond_relation (ps : List ℝ) (k : ℤ) (hp : 0 < law ps (k-1)) (hk : 0 < law ps k)
    (i : Fin ps.length) :
    (1-ps[i])*cond ps k i = ps[i]*(law ps (k-1)/law ps k)*(1-cond ps (k-1) i) := by
  have l := law_leave ps (k-1) i
  unfold cond
  field_simp
  unfold success at *
  rw [l]; ring!

theorem conditional_curvature (h : valid ps) (k : ℤ) (hp : 0 < law ps (k-1))
    (hk : 0 < law ps k) (eq : law ps (k+1) = law ps k) (i : Fin ps.length) :
    cond ps k i ≤ ps[i] ∧ ps[i] ≤ cond ps (k+1) i ∧
    (1-law ps (k-1)/law ps k)*(ps[i]*(1-ps[i])) ≤ cond ps (k+1) i - cond ps (k-1) i := by
  have hn : 0 < law ps (k+1) := eq.symm ▸ hk
  have h₀ : 0 < law ps (k+1-1) := by simpa using hk
  have m := cond_mono h (k+1) h₀ hn i
  rw [add_sub_cancel_right] at m
  refine local_curvature _ _ _ _ _ (h ps[i] (List.getElem_mem _))
    (cond_range h _ hp i).1 (cond_mono h k hp hk i) m (cond_range h _ hn i).2
    ⟨div_nonneg hp.le hk.le,(div_le_one hk).mpr (mode h k eq hk _)⟩
    (cond_relation ps k hp hk i) ?_
  have t := cond_relation ps (k+1) h₀ hn i
  rw [add_sub_cancel_right,eq,div_self hk.ne',mul_one] at t
  exact t

end Minc.PB
