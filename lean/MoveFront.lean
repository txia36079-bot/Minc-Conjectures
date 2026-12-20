import Hessian
import Update

namespace Minc.Hessian
variable {n : Nat} (A : Matrix n)

/-- Move a specified remaining row to the front of the Laplace expansion. -/
theorem front (rs cs : List (Fin n)) (t : Fin n) (ht : t ∈ rs) (hc : cs.Nodup)
    (x y : Fin n → Int) :
    form A (t :: rs.erase t) cs x y = form A rs cs x y := by
  have eq (i j : Fin n) :
      weight A (t :: rs.erase t) cs i j = weight A rs cs i j := by
    unfold weight
    rw [expand_row A rs _ t ht ((hc.erase i).erase j), expand]
  simp only [form, eq]

/-- Only the remaining rows contribute to the complementary weights. -/
theorem replace_matrix (B : Matrix n) (rs cs : List (Fin n))
    (same : ∀ t ∈ rs, B t = A t) (x y : Fin n → Int) :
    form B rs cs x y = form A rs cs x y := by
  simp only [form, weight, Update.same rs _ same]

end Minc.Hessian
