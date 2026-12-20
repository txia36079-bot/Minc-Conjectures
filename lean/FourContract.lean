import MoveFront
import PolarThree
import KernelPSD
import Contract

namespace Minc.Kernel
open Stable
variable {n : Nat} (A : Matrix n) (u s t v i : Fin n)

/-- Complementary trilinear form with rows u,s,t,v and column i removed.
This is the integral normalization, before division by the permanent. -/
def four := tri A (((rest u s).erase t).erase v) ((List.finRange n).erase i)

theorem four_swap_rows : four A u s t v i = four A u s v t i := by
  unfold four
  rw [List.erase_comm t v]

theorem four_flip (x y z : Fin n → Int) :
    four A u s t v i x y z = four A u s t v i y x z :=
  tri_flip A _ _ x y z ((range_nd n).erase i)

theorem four_swap (x y z : Fin n → Int) :
    four A u s t v i x y z = four A u s t v i x z y :=
  tri_swap A _ _ x y z

theorem four_contract (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t)
    (x y : Fin n → Int) :
    four A u s t v i (row A v) x y = bilinear A u s t i x y := by
  have hv := (List.mem_erase_of_ne hvt).mpr (rest_mem hvu hvs)
  have hc := (range_nd n).erase i
  rw [four, show row A v = (fun j => (A v j : Int)) from rfl,
    tri_contract A _ _ v x y hc, Hessian.front A _ _ v hv hc, bilinear_form]

theorem four_contract' (htu : t ≠ u) (hts : t ≠ s) (hvt : v ≠ t)
    (x y : Fin n → Int) :
    four A u s t v i (row A t) x y = bilinear A u s v i x y := by
  rw [four_swap_rows]
  exact four_contract A u s v t i htu hts hvt.symm x y

/-- Both row contractions recover the same column of the two-row kernel. -/
theorem four_double (htu : t ≠ u) (hts : t ≠ s)
    (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t) (z : Fin n → Int) :
    four A u s t v i (row A v) (row A t) z =
      ((List.finRange n).map fun j => z j * second A u s j i).sum := by
  rw [four_contract A u s t v i hvu hvs hvt, symm,
    bilinear_contract A u s t i htu hts]

end Minc.Kernel
