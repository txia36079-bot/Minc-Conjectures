import Schur

namespace Minc.Schur
variable {ι : Type} (B : Form ι) (z : Vec ι)

/-- The parallelogram identity for two independently scaled vectors. -/
theorem parallelogram (a b : Int) (x y : Vec ι) :
    M B z (diff a b x y) (diff a b x y) +
    M B z (diff a (-b) x y) (diff a (-b) x y) =
    2*(a*a*M B z x x + b*b*M B z y y) := by
  simp only [M_lin, M_symm B z x (diff _ _ _ _), M_symm B z y (diff _ _ _ _),
    Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  omega

theorem triangle (h : ∀ w, 0 ≤ M B z w w) (a b : Int) (x y : Vec ι) :
    M B z (diff a b x y) (diff a b x y) ≤
    2*(a*a*M B z x x + b*b*M B z y y) := by
  rw [← parallelogram]
  exact Int.le_add_of_nonneg_right (h _)

end Minc.Schur
