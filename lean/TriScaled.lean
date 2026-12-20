import CubicDiagonal

namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

theorem cubic_diagonal_scaled (hc : cs.Nodup) (len : cs.length = rs.length + 3)
    (r : Fin n) (hr : r ∉ rs) (y z : Fin n → Int) (hy : ∀ j, 0 ≤ y j)
    (P e : Int) (ha : 0 < tri A rs cs y y y) (_hp : 0 < P) (he : 0 < e)
    (hb : -tri A rs cs y y y*e ≤ P*tri A rs cs y y z ∧
      P*tri A rs cs y y z ≤ tri A rs cs y y y*e)
    (h₂ : -tri A rs cs y y y*e^2 ≤ P^2*tri A rs cs y z z ∧
      P^2*tri A rs cs y z z ≤ tri A rs cs y y y*e^2) :
    -1000*tri A rs cs y y y*e^3 ≤ P^3*tri A rs cs z z z ∧
      P^3*tri A rs cs z z z ≤ 1000*tri A rs cs y y y*e^3 := by
  rw [← tri_cube_scale A rs cs P z hc]
  apply cubic_diagonal A rs cs hc len r hr y _ hy e ha he
  · rw [tri_scale₃ A rs cs P y y z hc]
    exact hb
  · rw [tri_scale₂ A rs cs P y z _ hc, tri_scale₃ A rs cs P y z z hc,
      ← Int.mul_assoc P P]
    simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using h₂

end Minc.Stable
