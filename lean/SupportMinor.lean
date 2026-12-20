import HallBound
import Positive

namespace Minc

/-- A supporting edge extends to a perfect matching: use the residual
column capacity to check Hall's condition on the deleted matrix. -/
theorem support_minor_pos {n k : Nat} (A : Matrix n) (ha : Regular A k)
    (u i : Fin n) (pos : 0 < A u i) :
    0 < minor A [u] [i] := by
  have nd := Column.range_nodup n
  have go : 0 < expand A ((List.finRange n).erase u) ((List.finRange n).erase i) := by
    apply expand_pos A _ _ (nd.erase u) (nd.erase i)
    · rw [List.length_erase_of_mem (Column.range_mem u),
        List.length_erase_of_mem (Column.range_mem i)]
    intro S T hs _ sub _ cover
    apply hall_minor_bound A ha u i pos S T hs
    · exact fun mem => nd.not_mem_erase (sub mem)
    intro r hr j ne
    exact cover r hr j ((List.mem_erase_of_ne ne).mpr (Column.range_mem j))
  simpa only [minor, nd.erase_eq_filter, List.contains_cons, List.contains_nil,
    Bool.or_false, bne] using go

end Minc
