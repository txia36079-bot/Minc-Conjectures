import BandBackground
import WeightedKernel

namespace Minc.Kernel
variable {n : Nat} (A : Matrix n) (u s i j : Fin n)

private theorem remove_rows : rest u s = ((List.finRange n).erase u).erase s :=
  (double_erase u s).symm

theorem background_ss (hus : u ≠ s) :
    H A u s (row A s) (row A s) = (overlapNum A u s : Int) := by
  rw [H, remove_rows]
  exact form_overlap A u s hus

theorem background_su (hus : u ≠ s) :
    H A u s (row A s) (row A u) = (per A : Int) := by
  rw [H, remove_rows, Hessian.form_symm]
  exact form_per A u s hus

theorem background_uu (hus : u ≠ s) :
    H A u s (row A u) (row A u) = (overlapNum A s u : Int) := by
  rw [H, remove_rows, List.erase_comm u s]
  exact form_overlap A s u hus.symm

theorem background_is (hus : u ≠ s) :
    H A u s (unitZ i) (row A s) = (minor A [u] [i] : Int) := by
  rw [H, remove_rows]
  exact unit_first A u s i hus

theorem background_iu (hus : u ≠ s) :
    H A u s (unitZ i) (row A u) = (minor A [s] [i] : Int) := by
  rw [H, remove_rows, List.erase_comm u s]
  exact unit_first A s u i hus.symm

theorem background_ij (_hus : u ≠ s) :
    H A u s (unitZ i) (unitZ j) = second A u s i j := by
  rw [h_unit, unit_pick j (List.finRange n) (fun l => second A u s l i)
    (range_nd n) (Laplace.member j), second_symm]

end Minc.Kernel
