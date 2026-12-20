import BackgroundEntries

namespace Minc.Kernel
variable {n : Nat} (A : Matrix n) (u s t : Fin n)

private theorem row_linear_sum (hus : u ≠ s) (d : Fin n → Int) :
    H A u s (row A u) d =
    ((List.finRange n).map fun j => d j * minor A [s] [j]).sum := by
  have e : H A u s (row A u) d = H A u s d (row A u) := Hessian.form_symm A _ _ _ _
  rw [e,h_entries]
  congr 2
  funext j
  rw [← background_iu A u s j hus,h_unit]
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [Int.mul_assoc] at ih
    simp only [List.map_cons,List.sum_cons,ih,Int.mul_add,Int.mul_assoc,second_symm A u s i j]

theorem row_linear (hus : u ≠ s) (hts : t ≠ s) (d : Fin n → Int) :
    H A u s (row A u) d = H A t s (row A t) d := by
  rw [row_linear_sum A u s hus,row_linear_sum A t s hts]

theorem row_overlap (hus : u ≠ s) :
    H A u s (row A u) (row A t) = (overlapNum A s t:Int) := by
  rw [H,Hessian.form_symm,show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm,List.erase_comm u s]
  exact form_first A s u hus.symm (A t)

end Minc.Kernel
