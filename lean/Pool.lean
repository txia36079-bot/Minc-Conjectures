import Shuffle
import Laplace

/-! Each selected row contributes A r j labelled slots of column j. -/
namespace Minc.Sampling
variable {n : Nat}

def rowLabels (A : Matrix n) (r : Fin n) : List Nat :=
  (List.finRange n).flatMap fun j => List.replicate (A r j) j.val

def pool (A : Matrix n) (rows : List (Fin n)) : List Nat :=
  rows.flatMap (rowLabels A)

theorem pool_lt (A : Matrix n) (rows : List (Fin n)) (a : Nat)
    (ha : a ∈ pool A rows) : a < n := by
  obtain ⟨r, _, h⟩ := List.mem_flatMap.mp ha
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
  exact (List.mem_replicate.mp hj).2.symm ▸ j.isLt

theorem rowLabels_length (A : Matrix n) (r : Fin n) {k : Nat} (h : Regular A k) :
    (rowLabels A r).length = k := by
  simp only [rowLabels, List.length_flatMap, List.length_replicate, h.1 r]

theorem pool_length (A : Matrix n) (rows : List (Fin n)) {k : Nat} (h : Regular A k) :
    (pool A rows).length = rows.length * k := by
  induction rows with
  | nil => simp [pool]
  | cons r rows ih =>
    change (rowLabels A r ++ pool A rows).length = _
    rw [List.length_append, ih, rowLabels_length A r h, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem copies_eq_count (xs : List Nat) (a : Nat) : copies xs a = xs.count a := by
  unfold copies
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, List.count_cons, ih, Nat.add_comm]

theorem rowLabels_count (A : Matrix n) (r j : Fin n) :
    (rowLabels A r).count j.val = A r j := by
  have aux (cs : List (Fin n)) (hd : cs.Nodup) :
      (cs.flatMap fun i => List.replicate (A r i) i.val).count j.val =
        if j ∈ cs then A r j else 0 := by
    induction cs with
    | nil => simp
    | cons i cs ih =>
      obtain ⟨hi, hs⟩ := List.nodup_cons.mp hd
      by_cases he : i = j
      · subst i
        simp [List.count_append, List.count_replicate, ih hs, hi]
      · have ne : i.val ≠ j.val := fun h => he (Fin.ext h)
        simp [List.count_append, List.count_replicate, ih hs, ne, Ne.symm he, he]
  simpa [rowLabels, Laplace.member] using aux _ (range_nd n)

theorem pool_copies (A : Matrix n) (rows : List (Fin n)) (j : Fin n) :
    copies (pool A rows) j.val = (rows.map fun r => A r j).sum := by
  simp only [copies_eq_count, pool, List.count_flatMap, Function.comp_def, rowLabels_count]

end Minc.Sampling
