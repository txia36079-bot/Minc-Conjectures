import PBPoly
import PBBinary

namespace Minc.PB
open Stable

theorem eval_pos {m : ℕ} {F : ℕ → ℕ} (hf : ∃ k ≤ m, 0 < F k)
    (x : ℝ) (hx : 0 < x) : ∃ Z : ℝ, 0 < Z ∧ (gen m F).eval (x:ℂ) = Z := by
  refine ⟨∑ j ∈ Finset.range (m+1), (m.choose j:ℝ)*F j*x^j, ?_, ?_⟩
  · obtain ⟨k,hk,hp⟩ := hf
    apply Finset.sum_pos'
    · intro j _
      positivity
    · exact ⟨k,Finset.mem_range.mpr (by omega),
        mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (Nat.cast_pos.mpr hp))
          (pow_pos hx _)⟩
  · rw [gen_eval]
    conv_rhs => rw [← Complex.ofRealHom_eq_coe, map_sum]
    simp

theorem gen_nonzero {m : ℕ} {F : ℕ → ℕ} (hf : ∃ k ≤ m, 0 < F k) : gen m F ≠ 0 := by
  obtain ⟨Z,hz,e⟩ := eval_pos hf 1 one_pos
  intro h
  rw [h, Polynomial.eval_zero] at e
  exact hz.ne' (Complex.ofReal_eq_zero.mp e.symm)

theorem roots_nonpos {m : ℕ} {F : ℕ → ℕ} (hf : ∃ k ≤ m, 0 < F k)
    (hu : ∀ z : ℂ, 0 < z.im → (gen m F).eval z ≠ 0) :
    ∀ z : ℂ, (gen m F).eval z = 0 → z.im = 0 ∧ z.re ≤ 0 := by
  intro z h
  have hi : z.im = 0 := by
    apply le_antisymm (le_of_not_gt (fun p => hu z p h))
    by_contra! hn
    apply hu (star z) (by simpa [Complex.star_def] using hn)
    rw [gen_eval] at h ⊢
    simpa [Complex.star_def] using congrArg star h
  refine ⟨hi, le_of_not_gt fun p => ?_⟩
  obtain ⟨Z,hz,e⟩ := eval_pos hf z.re p
  rw [show (z.re:ℂ) = z by apply Complex.ext <;> simp [hi], h] at e
  exact hz.ne' (Complex.ofReal_eq_zero.mp e.symm)

theorem eval_one (m : ℕ) (F : ℕ → ℕ) :
    (gen m F).eval 1 = toC (binary m F (GI.real 1) (GI.real 1)) := by
  rw [binary_eval m F _ _ (by decide), toC_real, gen_eval]
  simp
end Minc.PB
