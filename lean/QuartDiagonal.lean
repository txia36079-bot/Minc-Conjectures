import QuartEval
import QuartContract
import QuarticUpper
import QuarticImag
import CubicDiagonal

namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

theorem quart_cross (hc : cs.Nodup) (len : cs.length = rs.length + 4)
    (r : Fin n) (hr : r ∉ rs) (y z : Fin n → Int) (hy : ∀ j, 0 ≤ y j)
    (X : GI) (hx : 0 < X.im) :
    let Q := quart A rs cs
    GI.cross (cubicGI (Q y y y y) (Q y y y z) (Q y y z z) (Q y z z z) X (GI.real 1))
      (quarticGI (Q y y y y) (Q y y y z) (Q y y z z) (Q y z z z) (Q z z z z) X (GI.real 1)) ≤ 0 := by
  let v := line y z X (GI.real 1)
  have hv (j) (_ : j ∈ cs) : 0 ≤ (v j).im := by
    simpa [v,line,GI.add_im,GI.mul_im] using Int.mul_nonneg (Int.le_of_lt hx) (hy j)
  have h := boundary_nonpos (putRow A r y) rs cs hc (by omega) v hv r
  rw [poly_putRow A rs cs r y v hr] at h
  have l : cs.length = (r::rs).length + 3 := by simp; omega
  have c := cubic_eval (putRow A r y) (r::rs) cs hc l y z X (GI.real 1)
  simp only [tri_putRow A rs cs r y _ _ _ hr hy hc] at c
  dsimp only
  rw [← c, ← quart_eval A rs cs hc len,GI.cross_real_mul,GI.cross_swap,GI.cross_real_mul,GI.cross_swap]
  unfold v at h
  omega

theorem quart_diagonal (hc : cs.Nodup) (len : cs.length = rs.length + 4)
    (r s : Fin n) (hr : r ∉ rs) (hs : s ∉ r::rs) (y z : Fin n → Int) (hy : ∀ j, 0 ≤ y j)
    (e : Int) (he : 0 < e) :
    let Q := quart A rs cs
    let a := Q y y y y
    0 < a → (-(a*e) ≤ Q y y y z ∧ Q y y y z ≤ a*e) →
    (-(a*e^2) ≤ Q y y z z ∧ Q y y z z ≤ a*e^2) →
    -(10000*a*(10*e)^4) ≤ Q z z z z ∧ Q z z z z ≤ 100000*a*(10*e)^4 := by
  intro Q a ha hb hc₂
  have l : cs.length = (r::rs).length + 3 := by simp; omega
  have c := cubic_diagonal (putRow A r y) (r::rs) cs hc l s hs y z hy e
  simp only [tri_putRow A rs cs r y _ _ _ hr hy hc,Int.neg_mul] at c
  have d := c ha he hb hc₂
  have b : -(a*(10*e)) ≤ Q y y y z ∧ Q y y y z ≤ a*(10*e) := by
    rw [Int.mul_left_comm]; omega
  have cc : -(a*(10*e)^2) ≤ Q y y z z ∧ Q y y z z ≤ a*(10*e)^2 := by
    rw [show (10*e)^2 = 100*e^2 by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; rw [show (100:Int)=10*10 by decide]; ac_rfl,Int.mul_left_comm]; omega
  have dd : -(a*(10*e)^3) ≤ Q y z z z ∧ Q y z z z ≤ a*(10*e)^3 := by
    rw [show (10*e)^3 = 1000*e^3 by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; rw [show (1000:Int)=10*10*10 by decide]; ac_rfl,Int.mul_left_comm]
    change -(1000*a*e^3) ≤ Q y z z z ∧ Q y z z z ≤ 1000*a*e^3 at d
    rw [Int.mul_assoc 1000] at d
    exact d
  have h := quart_cross A rs cs hc len r hr y z hy
  exact ⟨quartic_imag _ _ _ _ _ _ ha (by omega) b cc dd (h _ (by change 0 < 4*(10*e); omega)),
    quartic_upper _ _ _ _ _ _ ha (by omega) b cc dd (h _ (by change 0 < 4*(10*e); omega))⟩
end Minc.Stable
