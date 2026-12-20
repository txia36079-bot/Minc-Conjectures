import Std

/-!
Section 5, equation (4). K is the symmetric bilinear form P K_t with
integer coefficients. K a x = P hᵀx and K a a = P g_t, so the output
is P² M_t. The signature input is supplied in orthogonal-complement
form. This does not assume that the Schur complement is PSD.
-/
namespace Minc.Schur

variable {ι : Type}
abbrev Vec (ι : Type) := ι → Int

def diff (c d : Int) (x y : Vec ι) : Vec ι :=
  fun i => c * x i - d * y i

structure Form (ι : Type) where
  K : Vec ι → Vec ι → Int
  symm : ∀ x y, K x y = K y x
  lin : ∀ c d x y z, K (diff c d x y) z = c * K x z - d * K y z

variable (B : Form ι) (a : Vec ι)

def M (x y : Vec ι) : Int :=
  B.K a x * B.K a y - B.K a a * B.K x y

theorem kernel (x : Vec ι) : M B a x a = 0 := by
  unfold M
  rw [B.symm x a, Int.mul_comm, Int.sub_self]

theorem psd (hg : 0 < B.K a a)
    (hn : ∀ y, B.K y a = 0 → B.K y y ≤ 0)
    (x : Vec ι) : 0 ≤ M B a x x := by
  let y := diff (B.K a a) (B.K a x) x a
  have hy : B.K y a = 0 := by
    unfold y
    rw [B.lin, B.symm x a, Int.mul_comm, Int.sub_self]
  have hx : B.K y x ≤ 0 := by
    have ht := hn y hy
    rw [show B.K y y = B.K a a * B.K x y - B.K a x * B.K a y from
      B.lin _ _ _ _ y, B.symm a y, hy, Int.mul_zero, Int.sub_zero, B.symm x y] at ht
    exact Int.le_of_mul_le_mul_left (by simpa using ht : B.K a a * B.K y x ≤ B.K a a * 0) hg
  unfold y at hx
  rw [B.lin] at hx
  unfold M
  omega


theorem M_symm (x y : Vec ι) : M B a x y = M B a y x := by
  unfold M
  rw [B.symm x y, Int.mul_comm (B.K a x)]

theorem M_lin (c d : Int) (x y z : Vec ι) :
    M B a (diff c d x y) z = c * M B a x z - d * M B a y z := by
  unfold M
  rw [B.symm a (diff c d x y), B.lin, B.lin, B.symm x a, B.symm y a,
    Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub,
    Int.mul_assoc c, Int.mul_assoc d,
    Int.mul_left_comm (B.K a a) c, Int.mul_left_comm (B.K a a) d]
  omega

/-- Lemma 5.1's seminorm bound with a common integer scale L. -/
theorem both_bounds (x y : Vec ι) (L : Int)
    (h : ∀ w, 0 ≤ M B a w w) (hx : M B a x x ≤ L) (hy : M B a y y ≤ L) :
    M B a (diff 1 1 x y) (diff 1 1 x y) ≤ 4 * L ∧
    M B a (diff 1 (-1) x y) (diff 1 (-1) x y) ≤ 4 * L := by
  have hp := h (diff 1 (-1) x y)
  have hm := h (diff 1 1 x y)
  simp only [M_lin, M_symm B a x (diff _ _ _ _), M_symm B a y (diff _ _ _ _),
    Int.one_mul, Int.neg_mul] at hp hm ⊢
  omega
end Minc.Schur
