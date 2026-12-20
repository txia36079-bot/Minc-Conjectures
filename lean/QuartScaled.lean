import QuartAlgebra
import QuartDiagonal
namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))
theorem quart_diagonal_scaled (hc : cs.Nodup) (len : cs.length = rs.length + 4)
    (r s : Fin n) (hr : r ∉ rs) (hs : s ∉ r::rs) (y z : Fin n → Int) (hy : ∀ j, 0 ≤ y j)
    (P e : Int) (he : 0 < e) :
    let Q := quart A rs cs
    let a := Q y y y y
    0 < a → (-(a*e) ≤ P*Q y y y z ∧ P*Q y y y z ≤ a*e) →
    (-(a*e^2) ≤ P^2*Q y y z z ∧ P^2*Q y y z z ≤ a*e^2) →
    -(10000*a*(10*e)^4) ≤ P^4*Q z z z z ∧ P^4*Q z z z z ≤ 100000*a*(10*e)^4 := by
  intro Q a ha hb hc₂
  have h := quart_diagonal A rs cs hc len r s hr hs y (fun i => P*z i) hy e he ha
  rw [quart_homogeneous A rs cs P P P P z z z z hc,
    quart_scale₄ A rs cs P y y y z hc, quart_scale₃ A rs cs P y y z _ hc,
    quart_scale₄ A rs cs P y y z z hc, ← Int.mul_assoc P P] at h
  have sq : P^2 = P*P := by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  have fourth : P^4 = P*P*P*P := by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  rw [sq] at hc₂
  rw [fourth]
  exact h hb hc₂
end Minc.Stable
