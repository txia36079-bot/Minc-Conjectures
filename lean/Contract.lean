import ColumnIdentity
import Laplace

namespace Minc.Kernel
variable {n : Nat} (A : Matrix n) (u s t i j : Fin n)

private theorem masked (xs : List (Fin n)) (f : Fin n → Nat) :
    ((((xs.filter fun k => ![i,j].contains k).map f).sum : Nat) : Int) =
    (xs.map fun l => if i = l ∨ j = l then (0 : Int) else (f l : Int)).sum := by
  induction xs with
  | nil => rfl
  | cons l xs ih =>
    by_cases h : i = l ∨ j = l
    · have hl : [i,j].contains l := by simp [eq_comm, h] at *
      simp only [List.filter_cons, hl, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, List.map_cons, List.sum_cons, h, Int.zero_add, Int.natCast_add, ih]
    · have hl : [i,j].contains l = false := by simp [eq_comm, h] at *
      simp only [List.filter_cons, hl, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, List.map_cons, List.sum_cons, h, Int.zero_add, Int.natCast_add, ih]

theorem contract (htu : t ≠ u) (hts : t ≠ s) :
    ((List.finRange n).map fun l => row A t l * entry A u s t i j l).sum =
    second A u s j i := by
  rw [second_symm]
  by_cases e : i = j
  · simp [second, entry, e]
    generalize List.finRange n = xs
    induction xs <;> simp_all
  have ht : t ∈ rest u s := rest_mem htu hts
  simp only [second, e, if_false]
  change _ = (expand A (rest u s) (rest i j) : Int)
  rw [expand_row A _ _ t ht (rest_nodup i j)]
  simp only [rest_erase]
  unfold rest
  rw [masked]
  congr 2
  funext l
  by_cases h : i = l ∨ j = l <;> simp [entry, e, h, minor, row]


private theorem factor (xs : List (Fin n)) (c : Int) (f : Fin n → Int) :
    (xs.map fun l => c * f l).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.mul_add, ih]

/-- xᵀ(P K_t)A_t = xᵀ(P h), with actual complementary minors. -/
theorem bilinear_contract (htu : t ≠ u) (hts : t ≠ s) (x : Schur.Vec (Fin n)) :
    bilinear A u s t i x (row A t) =
      ((List.finRange n).map fun j => x j * second A u s j i).sum := by
  change ((List.finRange n).map fun j =>
    ((List.finRange n).map fun l => x j * row A t l * entry A u s t i j l).sum).sum = _
  congr 2
  funext j
  rw [← contract A u s t i j htu hts, ← factor]
  simp only [Int.mul_assoc]

end Minc.Kernel
