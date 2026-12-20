import Mathlib.Data.Complex.Norm
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

namespace Minc.PB

private theorem ceil_error (x : ℝ) (n : ℤ) (hn : 0 < (n:ℝ)) :
    |(⌈x*n⌉ : ℝ)/n-x| < 1/(n:ℝ) := by
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hn).mpr (Int.le_ceil _))),
    sub_lt_iff_lt_add, div_add' _ _ _ hn.ne', div_lt_div_iff_of_pos_right hn]
  linarith [Int.ceil_lt_add_one (x*n)]

theorem dense (g : ℂ → ℝ) (hg : Continuous g)
    (h : ∀ a b n : ℤ, 0 < b → 0 < n → g ((⟨a,b⟩ : ℂ) / n) ≤ 0) :
    ∀ z : ℂ, 0 < z.im → g z ≤ 0 := by
  intro z hz
  by_contra! pos
  obtain ⟨δ,hd,cont⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x:=z)) (g z) pos
  obtain ⟨m,hm⟩ := exists_nat_gt (2/δ)
  let n : ℤ := m
  have big : 2/δ < (n:ℝ) := by simpa [n] using hm
  have pn : 0 < (n:ℝ) := lt_trans (div_pos (by norm_num) hd) big
  have hn : 0 < n := Int.cast_pos.mp pn
  have small : 1/(n:ℝ)+1/(n:ℝ) < δ := by
    rw [← add_div,div_lt_iff₀ pn]
    linarith [(div_lt_iff₀ hd).mp big]
  let a := ⌈z.re*n⌉
  let b := ⌈z.im*n⌉
  have pb : 0 < b := Int.cast_pos.mp ((mul_pos hz pn).trans_le (Int.le_ceil _))
  let w := (⟨a,b⟩:ℂ) / n
  have near : dist w z < δ := by
    rw [Complex.dist_eq]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    simp only [w,Complex.sub_re,Complex.sub_im,Complex.div_intCast_re,Complex.div_intCast_im]
    exact lt_trans (add_lt_add (ceil_error z.re n pn) (ceil_error z.im n pn)) small
  have e := cont near
  rw [Real.dist_eq,abs_lt] at e
  have : g w ≤ 0 := h a b n pb hn
  linarith

end Minc.PB
