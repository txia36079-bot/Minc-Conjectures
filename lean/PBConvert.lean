import PBReal

namespace Minc.PB
open Stable

theorem convert_factors {m : ℕ} {F : ℕ → ℕ} (hf : ∃ k ≤ m, 0 < F k)
    (x : ℝ) (hx : 0 < x) (ps : List ℝ)
    (coeff : ∀ j : ℕ, (gen m F).coeff j =
      (gen m F).eval (x:ℂ)⁻¹ * (x:ℂ)^j * (law ps j:ℂ))
    (ev : (gen m F).eval 1 =
      (gen m F).eval (x:ℂ)⁻¹ * ((ps.map (fun p => 1-p+p*x)).prod:ℂ)) :
    ∃ Z : ℝ, 0 < Z ∧
      (∀ j : ℕ, (m.choose j:ℝ)*F j = Z*x^j*law ps j) ∧
      ((binary m F (GI.real 1) (GI.real 1)).re:ℝ) =
        Z*(ps.map (fun p => 1-p+p*x)).prod := by
  obtain ⟨Z,hz,ez⟩ := eval_pos hf x⁻¹ (inv_pos.mpr hx)
  rw [Complex.ofReal_inv] at ez
  refine ⟨Z,hz,?_,?_⟩
  · intro j
    have e := coeff j
    rw [gen_coeff,ez] at e
    apply Complex.ofReal_injective
    simpa using e
  · rw [eval_one,ez,←Complex.ofReal_mul] at ev
    exact congrArg Complex.re ev
end Minc.PB
