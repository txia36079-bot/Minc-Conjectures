import PBBinary
import PBPoly

namespace Minc.PB

private theorem unscale (u v : ℂ) (m : ℕ) (n : ℤ) (hn : 0<n)
    (h : ((n^m*u) * star ((n:ℂ)^(m+1)*v)).im ≤ 0) :
    ((((m:ℂ)+1)*u)*star v).im ≤ 0 := by
  have eq : ((n:ℂ)^m*u) * star ((n:ℂ)^(m+1)*v) =
      ((n:ℂ)^m * (n:ℂ)^(m+1))*(u*star v) := by
    simp only [star_mul,star_pow,star_intCast]
    ring
  rw [eq] at h
  rw [mul_assoc]
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have p := mul_pos (pow_pos pn m) (pow_pos pn (m+1))
  have q : (u*star v).im ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ p
    rw [← Complex.ofReal_intCast,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul] at h
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using h
  simpa using mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (m:ℝ)+1 by exact add_nonneg (Nat.cast_nonneg _) zero_le_one) q

theorem sign_grid (m : ℕ) (F : ℕ → ℕ) (s : Stable.BinarySign m F)
    (a b n : ℤ) (hb : 0 < b) (hn : 0 < n) :
    let z := (⟨a,b⟩ : ℂ) / n
    ((gen m F).derivative.eval z * star ((gen m F).eval z)).im ≤ 0 := by
  intro z
  cases m with
  | zero => simp [gen,Polynomial.monomial_zero_left]
  | succ m =>
    let X : GI := ⟨a,b⟩
    have h := s X hb n hn
    have l : (GI.cross (Stable.binary m (fun i => F (i+1)) X (GI.real n))
        (Stable.binary (m+1) F X (GI.real n)) : ℝ) ≤ 0 := by
      rw [Nat.add_sub_cancel] at h
      exact_mod_cast h
    rw [toC_cross,binary_eval _ _ _ _ hn,binary_eval _ _ _ _ hn] at l
    rw [gen_derivative,Polynomial.eval_mul,Polynomial.eval_C,gen_eval,gen_eval]
    apply unscale _ _ m n hn
    exact l

end Minc.PB
