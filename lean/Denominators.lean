import Positive
import Separation

namespace Minc
variable {n k q : Nat} {A : Matrix n}

/-- Even a zero entry has a strictly positive first minor. -/
theorem LocalMinimum.minor_pos (hm : LocalMinimum A k q)
    (budget : q*2 ≤ k) (hk : 2 ≤ k) (u i : Fin n) :
    0 < minor A [u] [i] := by
  rw [first_erase]
  apply expand_pos A _ _ ((range_nd n).erase u) ((range_nd n).erase i)
  · rw [List.length_erase_of_mem (Laplace.member u),
        List.length_erase_of_mem (Laplace.member i)]
  · exact deleted_hall hm budget hk (per_pos A hm.1 (by omega)) u i

theorem LocalMinimum.overlap_lower (hm : LocalMinimum A k q)
    (budget : q*2 ≤ k) (hk : 2 ≤ k) (u s : Fin n) :
    k ≤ overlapNum A u s := by
  have aux (l : List (Fin n)) :
      (l.map (A s)).sum ≤ (l.map fun j => A s j * minor A [u] [j]).sum := by
    induction l with
    | nil => exact Nat.le_refl 0
    | cons a l ih =>
      have b := Nat.mul_le_mul_left (A s a) (hm.minor_pos budget hk u a)
      rw [Nat.mul_one] at b
      exact Nat.add_le_add b ih
  exact Nat.le_trans (Nat.le_of_eq (hm.1.1 s).symm) (aux _)
end Minc
