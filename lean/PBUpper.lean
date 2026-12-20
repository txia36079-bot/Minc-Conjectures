import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.NormedSpace.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

open Complex
namespace Minc.PB
private theorem near_sign (d u v : ℂ) (t : ℝ) (hd : d ≠ 0) (ht : 0 < t)
    (h : 0 < (u * star v).re) :
    0 < ((d*u) * star (d*(-(t:ℂ)*I)*v)).im := by
  have eq : (d*u) * star (d*(-(t:ℂ)*I)*v) =
      (normSq d:ℂ) * (t:ℂ) * (u*star v) * I := by
    rw [star_def, ← mul_conj]
    simp only [map_mul, map_neg, conj_ofReal, conj_I]
    ring
  rw [eq, mul_I_im, mul_assoc, re_ofReal_mul, re_ofReal_mul]
  exact mul_pos (normSq_pos.mpr hd) (mul_pos ht h)

private theorem root_sign (v : ℂ) (n : ℕ) (hv : v ≠ 0) :
    0 < (((n:ℂ)+1)*v * star v).re := by
  rw [mul_assoc, star_def, mul_conj, ← ofReal_natCast, ← ofReal_one, ← ofReal_add,
      ← ofReal_mul, ofReal_re]
  exact mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) (normSq_pos.mpr hv)
open Filter Topology
private theorem find_pos (f : ℝ → ℝ) (hf : Continuous f) (h : 0 < f 0) (x : ℝ) (hx : 0 < x) :
    ∃ t : ℝ, 0 < t ∧ t < x ∧ 0 < f t := by
  have a : ∀ᶠ t : ℝ in 𝓝 0, 0 < f t := hf.continuousAt.eventually (Ioi_mem_nhds h)
  have b : ∀ᶠ t : ℝ in 𝓝 0, t < x := Iio_mem_nhds hx
  exact ((eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))).and ((b.and a).filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < x ∧ 0 < f t).exists

open Polynomial

variable {α : Type} [TopologicalSpace α]
def along (f : α → ℂ) : Prop :=
  Continuous (fun t => (f t).re) ∧ Continuous (fun t => (f t).im)

theorem along_mul {f g : α → ℂ} (hf : along f) (hg : along g) :
    along fun t => f t * g t := by
  simp only [along, mul_re, mul_im]
  exact ⟨(hf.1.mul hg.1).sub (hf.2.mul hg.2), (hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem along_eval (P : Polynomial ℂ) {f : α → ℂ} (hf : along f) :
    along (fun t => P.eval (f t)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [along, eval_add, add_re, add_im]
    exact ⟨hp.1.add hq.1, hp.2.add hq.2⟩
  | monomial n a =>
    simp only [eval_monomial]
    induction n with
    | zero =>
      simp only [pow_zero, mul_one]
      exact ⟨continuous_const, continuous_const⟩
    | succ n ih =>
      simp only [pow_succ, ← mul_assoc]
      exact along_mul ih hf

private theorem near_root (B Q : Polynomial ℂ) (z : ℂ) (hz : 0 < z.im)
    (hs : 0 < (B.eval z * star (Q.eval z)).re) :
    ∃ t : ℝ, 0 < t ∧ t < z.im ∧
      0 < (B.eval (z-t*I) * star (Q.eval (z-t*I))).re := by
  let f : ℝ → ℂ := fun t => z-t*I
  have hf : along f := by
    simp only [along, f, sub_re, sub_im, mul_I_re, mul_I_im, ofReal_im, ofReal_re,
      neg_zero, sub_zero]
    exact ⟨continuous_const, continuous_const.sub continuous_id⟩
  have hq := along_eval Q hf
  have hc : along (fun t => star (Q.eval (f t))) := by
    simp only [along, star_def, conj_re, conj_im]
    exact ⟨hq.1, hq.2.neg⟩
  exact find_pos _ (along_mul (along_eval B hf) hc).1 (by simpa [f] using hs) z.im hz

/-- Near an upper-half-plane root, evaluate just below the root. After removing
the common multiplicity factor, the required positive sign follows by continuity. -/
private theorem below_root (P Q : Polynomial ℂ) (z : ℂ) (n : ℕ)
    (hz : 0 < z.im) (hq : Q.eval z ≠ 0) (he : P = (X-C z)^(n+1)*Q) :
    ∃ w : ℂ, 0 < w.im ∧ 0 < ((derivative P).eval w * star (P.eval w)).im := by
  let B := C ((n:ℂ)+1)*Q + (X-C z)*derivative Q
  have hb : 0 < (B.eval z * star (Q.eval z)).re := by
    simpa only [B, eval_add, eval_mul, eval_sub, eval_C, eval_X, sub_self, zero_mul,
      add_zero] using root_sign _ n hq
  obtain ⟨t, ht, htz, hv⟩ := near_root B Q z hz hb
  let w := z-t*I
  refine ⟨w, ?_, ?_⟩
  · simpa only [w, sub_im, mul_I_im, ofReal_re] using sub_pos.mpr htz
  have hw : w-z = -(t:ℂ)*I := by unfold w; ring
  have hd : (w-z)^n ≠ 0 := by
    rw [hw]
    exact pow_ne_zero n (mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr ht.ne')) I_ne_zero)
  have hder : derivative P = (X-C z)^n*B := by
    rw [he, derivative_mul, derivative_pow_succ, derivative_X_sub_C, pow_succ]
    unfold B
    ring
  have hp : P.eval w = (w-z)^n * (-(t:ℂ)*I) * Q.eval w := by
    rw [he, eval_mul, eval_pow, eval_sub, eval_X, eval_C, pow_succ, hw]
  rw [hder, hp, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  exact near_sign _ _ _ t hd ht hv

/-- A nonpositive imaginary logarithmic derivative on the upper half-plane
excludes every root there, including roots of higher multiplicity. -/
theorem upper (P : Polynomial ℂ) (hp : P ≠ 0)
    (hs : ∀ z : ℂ, 0 < z.im → (P.derivative.eval z * star (P.eval z)).im ≤ 0) :
    ∀ z : ℂ, 0 < z.im → P.eval z ≠ 0 := by
  intro z hz he
  obtain ⟨Q, hQ, hnd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp z
  have hq : Q.eval z ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  have hk : 0 < P.rootMultiplicity z := (rootMultiplicity_pos hp).mpr he
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hn] at hQ
  obtain ⟨w, hw, hv⟩ := below_root P Q z n hz hq hQ
  exact not_lt_of_ge (hs w hw) hv

end Minc.PB
