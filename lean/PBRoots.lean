import PBUpper
import PBDense
import PBSign
import PBReal

namespace Minc.PB
open Complex

private theorem coords : along (fun z : ℂ => z) := by
  constructor
  · apply Metric.continuous_iff.mpr
    intro x ε he
    refine ⟨ε,he,fun y hy => ?_⟩
    rw [Real.dist_eq,←sub_re]
    exact (abs_re_le_norm _).trans_lt (by rwa [dist_eq_norm] at hy)
  · apply Metric.continuous_iff.mpr
    intro x ε he
    refine ⟨ε,he,fun y hy => ?_⟩
    rw [Real.dist_eq,←sub_im]
    exact (abs_im_le_norm _).trans_lt (by rwa [dist_eq_norm] at hy)

theorem gen_roots (m : ℕ) (F : ℕ → ℕ) (s : Stable.BinarySign m F)
    (hf : ∃ k ≤ m, 0 < F k) :
    ∀ z : ℂ, (gen m F).eval z = 0 → z.im = 0 ∧ z.re ≤ 0 := by
  let P := gen m F
  have cont : Continuous (fun z : ℂ => (P.derivative.eval z * star (P.eval z)).im) := by
    have a := along_eval P.derivative coords
    have b := along_eval P coords
    simp only [mul_im,star_def,conj_im,conj_re]
    exact (a.1.mul b.2.neg).add (a.2.mul b.1)
  exact roots_nonpos hf (upper P (gen_nonzero hf) (dense _ cont (sign_grid m F s)))
end Minc.PB
