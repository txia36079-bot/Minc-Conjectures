import CubicEval
import Interlace
import Boundary
import QuadEval
import Lorentz
namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

theorem quad_ortho (hc : cs.Nodup) (hlen : cs.length = rs.length + 2)
    (t z : Fin n → Int) (h : Hessian.form A rs cs t z = 0) (X Y : GI) :
    GI.real 2 * poly A (line t z X Y) rs cs =
      quadGI (Hessian.form A rs cs t t) (-(Hessian.form A rs cs z z)) X Y := by
  have hn (x : Int) : GI.real (-x) = 0 - GI.real x := by
    apply GI.ext <;> simp [GI.sub_re,GI.sub_im]
  have hs (x y : GI) : x-(0-y) = x+y := by
    apply GI.ext <;> simp [GI.sub_re,GI.sub_im,GI.add_re,GI.add_im] <;> omega
  have e := quad_eval A rs cs hc hlen t z X Y
  dsimp only at e
  rw [e,h,Int.mul_zero,GI.real_zero,GI.zero_mul,GI.zero_mul,GI.add_zero]
  unfold quadGI
  rw [hn,GI.sub_mul,GI.sub_mul,GI.zero_mul,GI.zero_mul,hs]

theorem line_sign (hc : cs.Nodup) (hl : rs.length < cs.length)
    (r : Fin n) (t z : Fin n → Int) (ht : ∀ j ∈ cs, 0 ≤ t j)
    (X : GI) (hx : 0 < X.im) (Y : Int) :
    let w := line t z X (GI.real Y)
    GI.cross (GI.real 2 * poly A w (r::rs) cs) (GI.real 6 * poly A w rs cs) ≤ 0 := by
  intro w
  have hw (j) (hj : j ∈ cs) : 0 ≤ (w j).im := by
    simpa [w,line,GI.add_im,GI.mul_im] using Int.mul_nonneg (Int.le_of_lt hx) (ht j hj)
  have h := boundary_nonpos A rs cs hc hl w hw r
  rw [GI.cross_real_mul,GI.cross_swap,GI.cross_real_mul,GI.cross_swap]
  omega
end Minc.Stable

namespace Minc.Stable
variable {n : Nat}
theorem mixed_direction (A : Matrix n) (rs cs : List (Fin n)) (r : Fin n)
    (hc : cs.Nodup) (hlen : cs.length = rs.length+3) (t z : Fin n → Int)
    (ht : ∀ i ∈ cs, 0 ≤ t i) (ha : 0 < tri A rs cs t t t)
    (hg : 0 < Hessian.form A (r::rs) cs t t) (hz : Hessian.form A (r::rs) cs t z = 0) :
    let K := Hessian.form A (r::rs) cs
    0 ≤ tri A rs cs t t t * (-K z z) ∧
      tri A rs cs t t t * (-K z z) ≤ -(3 * K t t * tri A rs cs t z z) := by
  have len : cs.length = (r::rs).length+2 := by simp [hlen]
  have h := Hessian.orthogonal A _ _ hc len t z hg hz
  apply mixed_bound _ (tri A rs cs t t z) _ (tri A rs cs z z z) _ _ ha hg (by omega)
  intro X hx Y _
  rw [← quad_ortho A _ cs hc len t z hz, ← cubic_eval A rs cs hc hlen]
  exact line_sign A rs cs hc (by omega) r t z ht X hx Y
end Minc.Stable
