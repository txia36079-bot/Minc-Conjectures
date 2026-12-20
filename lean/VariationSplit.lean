import GridExpansion
import PerCancel

namespace Minc
open Average
variable {n : Nat}

private theorem zero_rows (xs : List (Fin n)) :
    (xs.map fun _ => (0:Int)).sum = 0 := by
  induction xs <;> simp_all

/-- A row sum may be restricted to a repetition-free support list. -/
theorem restrict_rows (xs : List (Fin n)) (nd : xs.Nodup)
    (f : Fin n → Int) (out : ∀ i, i ∉ xs → f i = 0) :
    total (List.finRange n) f = total xs f := by
  have pick (i : Fin n) : (xs.map fun j => unitZ i j * f j).sum = f i := by
    by_cases h : i ∈ xs
    · exact unit_pick i xs f nd h
    · rw [out i h]
      have zero := List.map_congr_left (l := xs)
        (f := fun j => unitZ i j * f j) (g := fun _ => (0:Int)) (by
          intro j hj
          have ne : j ≠ i := by intro eq; subst j; contradiction
          simp [unitZ,unitN,ne])
      rw [zero,zero_rows]
  have col (j : Fin n) : ((List.finRange n).map (fun i => unitZ i j * f j)).sum = f j := by
    have flip (i : Fin n) : unitZ i j = unitZ j i := by
      by_cases eq : i = j
      · subst i; rfl
      · simp [unitZ, unitN, eq, Ne.symm eq]
    simp only [flip]
    exact unit_pick j _ (fun _ => f j) (range_nd n) (Laplace.member j)
  have e := Hessian.sum_exchange_int (List.finRange n) xs (fun i j => unitZ i j * f j)
  simpa only [total,pick,col] using e

theorem append_rows (xs ys : List (Fin n)) (f : Fin n → Int) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih => simp only [total,List.cons_append,List.map_cons,List.sum_cons,
      Int.add_assoc] at *; rw [ih]

theorem variation_split (A B : Matrix n) (U V : List (Fin n)) (nd : (U ++ V).Nodup) :
    variation B (pathDelta A U V) (List.finRange n) (List.finRange n) =
      total U (fun s => gradient B s (meanDelta A U s)) +
      total V (fun s => gradient B s (meanDelta A V s)) := by
  let f := fun s => gradient B s (pathDelta A U V s)
  have outside (s : Fin n) (hs : s ∉ U ++ V) : f s = 0 := by
    obtain ⟨hu,hv⟩ := not_or.mp (mt List.mem_append.mpr hs)
    simp only [f,gradient,pathDelta,if_neg hu,if_neg hv,Int.zero_mul,zero_rows]
  have full : variation B (pathDelta A U V) (List.finRange n) (List.finRange n) =
      total (List.finRange n) f := by
    simp only [variation,total,f,gradient,first_erase]
  rw [full,restrict_rows _ nd f outside,append_rows]
  congr 1
  · unfold total
    congr 1
    apply List.map_congr_left
    intro s hs
    simp only [f,gradient,pathDelta,if_pos hs]
  · unfold total
    congr 1
    apply List.map_congr_left
    intro s hs
    have no : s ∉ U := fun h => (List.pairwise_append.mp nd).2.2 s h s hs rfl
    simp only [f,gradient,pathDelta,if_neg no,if_pos hs]

end Minc
