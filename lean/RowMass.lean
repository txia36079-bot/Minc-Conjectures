import RowDifference

namespace Minc
open Average
variable {n k : Nat} (A : Matrix n) (u s : Fin n)

/-- The positive part of the row difference is bounded by the first row. -/
theorem row_mass (ha : Regular A k) :
    0 ≤ total (List.finRange n) (fun j => max (rowDiff A u s j) 0) ∧
    total (List.finRange n) (fun j => max (rowDiff A u s j) 0) ≤ (k : Int) := by
  have aux (xs : List (Fin n)) :
      0 ≤ total xs (fun j => max (rowDiff A u s j) 0) ∧
      total xs (fun j => max (rowDiff A u s j) 0) ≤ ((xs.map (A u)).sum : Int) := by
    induction xs with
    | nil => simp [total]
    | cons i xs ih =>
      simp only [total,List.map_cons,List.sum_cons,Int.natCast_add,rowDiff] at ih ⊢
      omega
  simpa only [ha.1 u] using aux (List.finRange n)

/-- Equal row totals make the absolute mass exactly twice the positive mass. -/
theorem row_mass_eq (ha : Regular A k) :
    total (List.finRange n) (fun j => ((rowDiff A u s j).natAbs : Int)) =
    2*total (List.finRange n) (fun j => max (rowDiff A u s j) 0) := by
  have aux (xs : List (Fin n)) :
      total xs (fun j => ((rowDiff A u s j).natAbs : Int)) + total xs (rowDiff A u s) =
      2*total xs (fun j => max (rowDiff A u s j) 0) := by
    induction xs with
    | nil => simp [total]
    | cons i xs ih =>
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      omega
  simpa only [rowDiff_sum A u s ha,Int.add_zero] using aux (List.finRange n)

theorem row_mass_abs (ha : Regular A k) :
    total (List.finRange n) (fun j => ((rowDiff A u s j).natAbs : Int)) ≤ 2*(k : Int) := by
  rw [row_mass_eq A u s ha]
  exact Int.mul_le_mul_of_nonneg_left (row_mass A u s ha).2 (by decide)

end Minc
