import Schur

/-! Cauchy–Schwarz for the integral Schur complement, including its kernel. -/
namespace Minc.Schur
variable {ι : Type} (B : Form ι) (a : Vec ι)

private theorem cauchy_pos (h : ∀ w, 0 ≤ M B a w w) (x y : Vec ι)
    (hx : 0 < M B a x x) :
    M B a x y * M B a x y ≤ M B a x x * M B a y y := by
  let z := diff (M B a x x) (M B a x y) y x
  have hz : M B a x z = 0 := by
    unfold z
    rw [M_symm, M_lin, M_symm B a y x, Int.mul_comm, Int.sub_self]
  have hh := h z
  rw [show M B a z z =
    M B a x x * M B a y z - M B a x y * M B a x z from M_lin B a _ _ _ _ z,
    hz, Int.mul_zero, Int.sub_zero, M_symm B a y z] at hh
  have hn : 0 ≤ M B a z y :=
    Int.le_of_mul_le_mul_left (by simpa using hh : M B a x x * 0 ≤ M B a x x * M B a z y) hx
  unfold z at hn
  rw [M_lin] at hn
  exact Int.le_of_sub_nonneg hn

theorem cauchy (h : ∀ w, 0 ≤ M B a w w) (x y : Vec ι) :
    M B a x y * M B a x y ≤ M B a x x * M B a y y := by
  by_cases hx : 0 < M B a x x
  · exact cauchy_pos B a h x y hx
  by_cases hy : 0 < M B a y y
  · rw [M_symm B a x y, Int.mul_comm (M B a x x)]
    exact cauchy_pos B a h y x hy
  have ex : M B a x x = 0 := by have := h x; omega
  have ey : M B a y y = 0 := by have := h y; omega
  have hp := h (diff 1 (-1) x y)
  have hm := h (diff 1 1 x y)
  simp only [M_lin, M_symm B a x (diff _ _ _ _), M_symm B a y (diff _ _ _ _),
    M_symm B a y x, ex, ey, Int.one_mul, Int.neg_mul] at hp hm
  have e : M B a x y = 0 := by omega
  simp [ex,e]

theorem null_cross (h : ∀ w, 0 ≤ M B a w w) (x y : Vec ι)
    (hx : M B a x x = 0) : M B a x y = 0 := by
  have hc := cauchy B a h x y
  rw [hx,Int.zero_mul] at hc
  by_cases hp : 0 < M B a x y
  · have := Int.mul_pos hp hp
    omega
  by_cases hn : M B a x y < 0
  · have := Int.mul_pos_of_neg_of_neg hn hn
    omega
  omega

end Minc.Schur
