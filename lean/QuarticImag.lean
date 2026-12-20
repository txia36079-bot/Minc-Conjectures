import QuarticGI
import QuarticLower

namespace Minc.Stable

private theorem eval_cubic_imag (A B C D x : Int) :
    cubicGI A B C D ⟨0,x⟩ (GI.real 1) = ⟨D-3*B*x^2,3*C*x-A*x^3⟩ := by
  apply GI.ext <;>
    simp [cubicGI,GI.mul_re,GI.mul_im,GI.add_re,GI.add_im,Int.pow_succ,
      Int.mul_assoc,Int.neg_mul] <;> omega

private theorem eval_quartic_imag (A B C D E x : Int) :
    quarticGI A B C D E ⟨0,x⟩ (GI.real 1) =
      ⟨A*x^4-6*C*x^2+E,4*D*x-4*B*x^3⟩ := by
  unfold quarticGI
  rw [eval_cubic_imag,eval_cubic_imag]
  apply GI.ext <;>
    simp [GI.mul_re,GI.mul_im,GI.add_re,GI.add_im,Int.pow_succ,
      Int.mul_sub,Int.mul_assoc,Int.neg_mul,Int.mul_left_comm x, Int.mul_comm x D] <;> omega

theorem quartic_imag (A B C D E e : Int) (ha : 0 < A) (he : 0 < e)
    (hb : -(A*e) ≤ B ∧ B ≤ A*e)
    (hc : -(A*e^2) ≤ C ∧ C ≤ A*e^2)
    (hd : -(A*e^3) ≤ D ∧ D ≤ A*e^3)
    (h : GI.cross (cubicGI A B C D ⟨0,4*e⟩ (GI.real 1))
      (quarticGI A B C D E ⟨0,4*e⟩ (GI.real 1)) ≤ 0) :
    -(10000*A*e^4) ≤ E := by
  apply quartic_lower A B C D E e ha he hb hc hd
  rw [eval_cubic_imag,eval_quartic_imag] at h
  simp only [GI.cross,GI.mul_im,GI.conj_re,GI.conj_im,Int.mul_neg] at h
  omega

end Minc.Stable
