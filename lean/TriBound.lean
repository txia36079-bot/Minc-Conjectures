import MixedDirection
import CubicTest
import MoveFront

namespace Minc.Stable
theorem tri_bound {n : Nat} (A : Matrix n) (rs cs : List (Fin n))
    (hc : cs.Nodup) (len : cs.length = rs.length + 3)
    (r : Fin n) (hr : r ∉ rs) (t z : Fin n → Int) (ht : ∀ j, 0 ≤ t j)
    (ha : 0 < tri A rs cs t t t)
    (hb : -tri A rs cs t t t ≤ tri A rs cs t t z ∧ tri A rs cs t t z ≤ tri A rs cs t t t)
    (hc' : -(8*tri A rs cs t t t) ≤ tri A rs cs t z z ∧
      tri A rs cs t z z ≤ 8*tri A rs cs t t t) :
    -(1000*tri A rs cs t t t) ≤ tri A rs cs z z z ∧
      tri A rs cs z z z ≤ 1000*tri A rs cs t t t := by
  let B : Matrix n := fun i => if i = r then fun j => (t j).toNat else A i
  have same (i) (hi : i ∈ rs) : B i = A i := by
    have h : i ≠ r := fun e => hr (e ▸ hi)
    simp [B,h]
  have eq (x y w : Fin n → Int) : tri B rs cs x y w = tri A rs cs x y w := by
    simp only [tri_form,Hessian.replace_matrix A B rs _ same]
  have er : (fun j => (B r j : Int)) = t := by
    funext j
    simp [B,Int.toNat_of_nonneg (ht j)]
  have ek (x y : Fin n → Int) : Hessian.form B (r::rs) cs x y = tri A rs cs t x y := by
    rw [← tri_contract B rs cs r x y hc,er,eq]
  apply cubic_test _ _ _ _ ha hb hc'
  intro X hx
  have h := line_sign B rs cs hc (by omega) r t z (fun j _ => ht j) X hx 1
  dsimp only at h
  rw [GI.real_one,quad_eval B _ cs hc (by simp [len]),cubic_eval B rs cs hc len] at h
  simpa only [GI.mul_one,ek,eq,derivGI] using h
end Minc.Stable
