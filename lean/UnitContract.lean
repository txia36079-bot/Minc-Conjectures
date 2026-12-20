import PolarThree
import Coordinate
import KernelPSD
import GContract

namespace Minc.Stable
variable {n : Nat} (A : Matrix n)

/-- Fixing one of the three free columns leaves a quadratic minor form. -/
theorem tri_unit (rs cs : List (Fin n)) (i : Fin n) (x y : Fin n → Int)
    (hc : cs.Nodup) (hi : i ∈ cs) :
    tri A rs cs (unitZ i) x y = Hessian.form A rs (cs.erase i) x y := by
  rw [tri_form]
  exact unit_pick i cs (fun j => Hessian.form A rs (cs.erase j) x y) hc hi

/-- In the three-row deletion this contraction is exactly P times K_t. -/
theorem tri_unit_kernel (u s t i : Fin n) (x y : Fin n → Int) :
    tri A ((Kernel.rest u s).erase t) (List.finRange n) (unitZ i) x y =
      Kernel.bilinear A u s t i x y := by
  rw [tri_unit A _ _ i x y (range_nd n) (Laplace.member i), Kernel.bilinear_form]

end Minc.Stable
