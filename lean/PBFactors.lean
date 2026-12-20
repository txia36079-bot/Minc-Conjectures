import PBRepresentation
import PBMoment
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff

namespace Minc.PB
open Polynomial

private theorem factor_param (r : ℂ) (hr : r.im = 0 ∧ r.re ≤ 0)
    (x : ℝ) (hx : 0 < x) :
    ∃ p : ℝ, (0 ≤ p ∧ p ≤ 1) ∧
      ((x:ℂ)⁻¹-r)*(1-(p:ℂ)) = -r ∧ ((x:ℂ)⁻¹-r)*p*x = 1 := by
  let p := x⁻¹/(x⁻¹-r.re)
  have hi := inv_pos.mpr hx
  have hd : 0 < x⁻¹-r.re := sub_pos.mpr (lt_of_le_of_lt hr.2 hi)
  have a : (x⁻¹-r.re)*p = x⁻¹ := mul_div_cancel₀ _ hd.ne'
  have b := congrArg Complex.ofReal a
  have rr : (r.re:ℂ) = r := Complex.ext rfl hr.1.symm
  rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_inv,rr] at b
  refine ⟨p,⟨div_nonneg hi.le hd.le,(div_le_one hd).mpr (by linarith [hr.2])⟩,?_,?_⟩
  · rw [mul_sub,mul_one,b]; ring
  · rw [b,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne')]

theorem factors (rs : List ℂ) (hr : ∀ r ∈ rs, r.im = 0 ∧ r.re ≤ 0)
    (x : ℝ) (hx : 0 < x) :
    let P := (rs.map fun r => X - C r).prod
    ∃ ps : List ℝ, valid ps ∧
      (∀ j : ℕ, P.coeff j = P.eval (x:ℂ)⁻¹ * (x:ℂ)^j * (law ps j:ℂ)) ∧
      P.eval 1 = P.eval (x:ℂ)⁻¹ * ((ps.map (fun p => 1-p+p*x)).prod:ℂ) := by
  induction rs with
  | nil =>
    refine ⟨[],by simp [valid],?_,by simp⟩
    intro j
    cases j with
    | zero => simp [law]
    | succ j => simp [law,coeff_one,show (j:ℤ)+1 ≠ 0 by omega]
  | cons r rs ih =>
    obtain ⟨ps,v,cf,ev⟩ := ih (fun z hz => hr z (List.mem_cons_of_mem _ hz))
    obtain ⟨p,hp,a,b⟩ := factor_param r (hr r List.mem_cons_self) x hx
    let P := (rs.map fun r => X - C r).prod
    refine ⟨p::ps,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact hp
      · exact v z h
    · intro j
      change coeff ((X-C r)*P) j = eval _ ((X-C r)*P) * _ * _
      rw [eval_mul,eval_sub,eval_X,eval_C,sub_mul,coeff_sub,coeff_C_mul,law]
      cases j with
      | zero =>
        rw [coeff_X_mul_zero,cf,law_zero ps (((0:ℕ):ℤ)-1) (Or.inl (by decide)),mul_zero,add_zero,
          Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
        rw [zero_sub,← neg_mul, ← a]
        ring
      | succ j =>
        rw [coeff_X_mul,cf,cf,Nat.cast_succ,add_sub_cancel_right,Complex.ofReal_add,
          Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,pow_succ]
        calc
          _ = ((x:ℂ)⁻¹-r)*p*x * (P.eval (x:ℂ)⁻¹ * (x:ℂ)^j * (law ps j:ℂ)) +
              ((x:ℂ)⁻¹-r)*(1-(p:ℂ)) * (P.eval (x:ℂ)⁻¹ * ((x:ℂ)^j*x) *
                (law ps ((j:ℤ)+1):ℂ)) := by rw [a,b]; ring
          _ = _ := by ring
    · change eval 1 ((X-C r)*P) = eval _ ((X-C r)*P) * _
      rw [eval_mul,eval_sub,eval_X,eval_C,ev,eval_mul,eval_sub,eval_X,eval_C,
        List.map_cons,List.prod_cons,Complex.ofReal_mul,Complex.ofReal_add,
        Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul]
      have e : 1-r = ((x:ℂ)⁻¹-r)*(1-p+p*x) := by
        rw [mul_add,a,← mul_assoc,b]
        ring
      rw [e]
      ring
end Minc.PB
