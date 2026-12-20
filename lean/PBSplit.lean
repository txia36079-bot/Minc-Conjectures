import PBFactors
import Mathlib.Algebra.Polynomial.Splits

namespace Minc.PB
open Polynomial

theorem split_factors (P : Polynomial ℂ) (hs : P.Splits (RingHom.id ℂ))
    (hr : ∀ z : ℂ, P.eval z = 0 → z.im = 0 ∧ z.re ≤ 0) (x : ℝ) (hx : 0 < x) :
    ∃ ps : List ℝ, valid ps ∧
      (∀ j : ℕ, P.coeff j = P.eval (x:ℂ)⁻¹ * (x:ℂ)^j * (law ps j:ℂ)) ∧
      P.eval 1 = P.eval (x:ℂ)⁻¹ * ((ps.map (fun p => 1-p+p*x)).prod:ℂ) := by
  have roots_ok : ∀ z ∈ P.roots.toList, z.im = 0 ∧ z.re ≤ 0 :=
    fun z hz => hr z (isRoot_of_mem_roots (Multiset.mem_toList.mp hz))
  obtain ⟨ps,v,cf,ev⟩ := factors P.roots.toList roots_ok x hx
  have dec : P = C P.leadingCoeff * (P.roots.toList.map fun r => X-C r).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact eq_prod_roots_of_splits_id hs
  refine ⟨ps,v,?_,?_⟩
  · intro j
    rw [dec,coeff_C_mul,cf,eval_mul,eval_C]
    simp only [mul_assoc]
  · rw [dec,eval_mul,eval_C,ev,eval_mul,eval_C,mul_assoc]
end Minc.PB
