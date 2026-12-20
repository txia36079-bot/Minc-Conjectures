import Overlap
import Update

/-! Replacing a single row leaves its cofactors unchanged. -/
namespace Minc
variable {n : Nat} (A B : Matrix n) (u s : Fin n)

theorem one_row_expansion (same : ∀ r, r ≠ u → B r = A r) :
    per B = Laplace.sum (List.finRange n) (fun j => B u j * minor A [u] [j]) := by
  have eq (j : Fin n) : minor B [u] [j] = minor A [u] [j] := by
    rw [first_erase, first_erase]
    exact Update.same _ _ (fun r hr => same r ((range_nd n).mem_erase_iff.mp hr).1)
  rw [laplace_row B u]
  simp only [eq, Laplace.sum]

theorem one_row (same : ∀ r, r ≠ u → B r = A r) (row : B u = A s) :
    per B = overlapNum A u s := by
  rw [one_row_expansion A B u same, row]
  rfl

end Minc
