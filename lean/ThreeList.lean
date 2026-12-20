import Hessian
import BaseThree

namespace Minc.Hessian
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

theorem three_form (i j k : Fin n) (x y : Fin n → Int) :
    form A rs [i,j,k] x y =
    let a : Int := weight A rs [i,j,k] j k
    let b : Int := weight A rs [i,j,k] i k
    let c : Int := weight A rs [i,j,k] i j
    x i * (b * y k + c * y j) + x j * (a * y k + c * y i) +
      x k * (a * y j + b * y i) := by
  simp only [form, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    diag, Int.natCast_zero, Int.mul_zero, Int.zero_add, Int.add_zero,
    symm A rs [i,j,k] j i, symm A rs [i,j,k] k i, symm A rs [i,j,k] k j, Int.mul_add]
  ac_rfl

theorem orthogonal_three (hc : cs.Nodup) (hl : cs.length = 3)
    (hlen : cs.length = rs.length + 2)
    (ha : ∀ r ∈ rs, ∀ c ∈ cs, 0 < A r c)
    (x y : Fin n → Int) (hy : ∀ c ∈ cs, 0 < y c)
    (hxy : form A rs cs x y = 0) : form A rs cs x x ≤ 0 := by
  obtain _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨l, cs⟩⟩⟩⟩ := cs <;> simp at hl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
  rw [three_form] at hxy ⊢
  have pos := fun {p q : Fin n} (hp : p ∈ [i,j,k]) (hq : q ∈ [i,j,k]) (he : p ≠ q) =>
    Int.ofNat_pos.mpr (offdiag A rs [i,j,k] hlen ha hp hq he)
  exact base_three _ _ _ _ _ _ _ _ _
    (pos (by simp) (by simp) hc.2.1)
    (pos (by simp) (by simp) hc.1.2)
    (pos (by simp) (by simp) hc.1.1)
    (hy i (by simp)) (hy j (by simp)) (hy k (by simp)) hxy
end Minc.Hessian
