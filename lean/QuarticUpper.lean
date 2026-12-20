import QuarticGI

namespace Minc
open Stable

private theorem cubic_coords (A B C D e : Int) :
    let X : GI := ⟨4*e,4*e⟩
    let p := cubicGI A B C D X (GI.real 1)
    p.re = -(128*(A*e^3)) + 12*(C*e) + D ∧
    p.im = 128*(A*e^3) + 96*(B*e^2) + 12*(C*e) := by
  simp only [cubicGI,GI.real_one,GI.mul_one,GI.add_re,GI.add_im,GI.mul_re,GI.mul_im,
    GI.real_re,GI.real_im,Int.zero_mul,Int.sub_zero,Int.add_zero]
  simp only [Int.sub_mul,Int.add_mul,Int.sub_self,Int.zero_mul,Int.zero_sub,
    Int.add_zero,Int.zero_add,Int.mul_neg,Int.neg_mul]
  have f : A*(4*e)*(4*e)*(4*e) = 64*(A*e^3) := by
    rw [show (64:Int)=4*4*4 by rfl]
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
    ac_rfl
  have g : 3*B*(4*e)*(4*e) = 48*(B*e^2) := by
    rw [show (48:Int)=3*4*4 by rfl]
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
    ac_rfl
  have h : 3*C*(4*e) = 12*(C*e) := by rw [show (12:Int)=3*4 by rfl]; ac_rfl
  omega

private theorem move_bound (a b e : Int) (he : 0 < e) (h : -a ≤ b ∧ b ≤ a) :
    -(a*e) ≤ b*e ∧ b*e ≤ a*e := by
  rw [← Int.neg_mul]
  exact ⟨Int.mul_le_mul_of_nonneg_right h.1 (Int.le_of_lt he),
    Int.mul_le_mul_of_nonneg_right h.2 (Int.le_of_lt he)⟩

private theorem product_upper (a b x y : Int) (hx : -a ≤ x ∧ x ≤ a)
    (hy : -b ≤ y ∧ y ≤ b) : x*y ≤ a*b := by
  have h := Int.mul_nonneg (show 0 ≤ a-x by omega) (show 0 ≤ b+y by omega)
  have k := Int.mul_nonneg (show 0 ≤ a+x by omega) (show 0 ≤ b-y by omega)
  simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub] at h k
  omega

private theorem upper_scalar (a b e E x y u v : Int)
    (ha : 0 < a) (he : 0 < e) (eq : a*e=b)
    (hx : -(141*a) ≤ x ∧ x ≤ 141*a) (hy : 20*a ≤ y ∧ y ≤ 236*a)
    (hu : E-140*b ≤ u) (hv : -(236*b) ≤ v ∧ v ≤ 236*b)
    (test : y*(4*e*x - 4*e*y + u) ≤ x*(4*e*y + 4*e*x + v)) :
    E ≤ 100000*b := by
  apply Int.le_of_not_gt
  intro bad
  have hb : 0 < b := eq ▸ Int.mul_pos ha he
  have xx := move_bound _ _ e he hx
  have yy := move_bound (236*a) y e he (by omega)
  rw [Int.mul_assoc 141,eq,Int.mul_comm x e] at xx
  rw [Int.mul_assoc 236,eq,Int.mul_comm y e] at yy
  rw [Int.mul_assoc 4,Int.mul_assoc 4] at test
  have lo := Int.mul_le_mul hy.1 (show 98000*b ≤ 4*(e*x) - 4*(e*y) + u by omega)
    (by omega) (by omega)
  have hi := product_upper _ (1800*b) _ (4*(e*y)+4*(e*x)+v) hx (by omega)
  rw [Int.mul_assoc 20,Int.mul_left_comm a 98000] at lo
  rw [Int.mul_assoc 141,Int.mul_left_comm a 1800] at hi
  have := Int.mul_pos ha hb
  omega

/-- Testing at 4e+4ei gives a positive imaginary part in the cubic
factor. The sign of the cross product then bounds the quartic above. -/
theorem quartic_upper (A B C D E e : Int) (ha : 0 < A) (he : 0 < e)
    (hb : -(A*e) ≤ B ∧ B ≤ A*e)
    (hc : -(A*e^2) ≤ C ∧ C ≤ A*e^2)
    (hd : -(A*e^3) ≤ D ∧ D ≤ A*e^3)
    (test : GI.cross (cubicGI A B C D ⟨4*e,4*e⟩ (GI.real 1))
      (quarticGI A B C D E ⟨4*e,4*e⟩ (GI.real 1)) ≤ 0) :
    E ≤ 100000*A*e^4 := by
  let X : GI := ⟨4*e,4*e⟩
  let p := cubicGI A B C D X (GI.real 1)
  let q := cubicGI B C D E X (GI.real 1)
  have t : p.im*(4*e*p.re - 4*e*p.im + q.re) ≤ p.re*(4*e*p.im + 4*e*p.re + q.im) := by
    change GI.cross p (X*p + GI.real 1*q) ≤ 0 at test
    rw [GI.real_one,GI.one_mul,GI.cross,GI.mul_im,GI.conj_im,GI.conj_re,GI.add_im,GI.add_re,
      GI.mul_im,GI.mul_re,Int.mul_neg] at test
    change -(p.re*(4*e*p.im+4*e*p.re+q.im)) + p.im*(4*e*p.re-4*e*p.im+q.re) ≤ 0 at test
    omega
  have b₂ := move_bound _ _ (e^2) (Int.pow_pos he) hb
  have b₃ := move_bound _ _ (e^3) (Int.pow_pos he) hb
  have c₁ := move_bound _ _ e he hc
  have c₂ := move_bound _ _ (e^2) (Int.pow_pos he) hc
  have d₁ := move_bound _ _ e he hd
  obtain ⟨pr,pi⟩ := cubic_coords A B C D e
  obtain ⟨qr,qi⟩ := cubic_coords B C D E e
  rw [Int.mul_assoc 100000]
  apply upper_scalar (A*e^3) (A*e^4) e E p.re p.im q.re q.im
    (Int.mul_pos ha (Int.pow_pos he)) he (by rw [Int.mul_assoc, ← Int.pow_succ]) _ _ _ _ t
  all_goals
    simp only [p,q,X,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_assoc] at pr pi qr qi b₂ b₃ c₁ c₂ d₁ hd ⊢
    omega

end Minc
