import Denominators

namespace Minc
variable {n k q : Nat} {A : Matrix n} {S T : List (Fin n)}

/-- A nontrivial partition of the rows of a local minimum has a column
incident to both parts. Otherwise Hall's inequalities on the two parts
would force a proper square block. -/
theorem LocalMinimum.mixed (hm : LocalMinimum A k q) (budget : q*2 ≤ k) (hk : 2 ≤ k)
    (partition : (S ++ T).Perm (List.finRange n)) (hs : S ≠ []) (ht : T ≠ []) :
    ∃ u ∈ S, ∃ s ∈ T, ∃ i, 0 < A u i ∧ 0 < A s i := by
  obtain ⟨ndS,ndT,sep⟩ := List.pairwise_append.mp (partition.nodup_iff.mpr (range_nd n))
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil S hs
  obtain ⟨s,hst⟩ := List.exists_mem_of_ne_nil T ht
  have out : s ∉ S := fun h => sep s h s hst rfl
  let C := (List.finRange n).filter fun i => S.any fun r => decide (0 < A r i)
  have ndC : C.Nodup := List.Nodup.sublist List.filter_sublist (range_nd n)
  have mem (i : Fin n) : i ∈ C ↔ ∃ r ∈ S, 0 < A r i := by
    simp [C,List.any_eq_true,Laplace.member]
  have cover : ∀ r ∈ S, ∀ i, 0 < A r i → i ∈ C :=
    fun r hr i h => (mem i).mpr ⟨r,hr,h⟩
  have lo := hall_bound A hm.1 (by omega) S C ndS ndC cover
  apply Classical.byContradiction
  intro bad
  have away : ∀ r ∈ T, ∀ i, 0 < A r i → i ∈ outside C := by
    intro r hr i h
    apply outside_mem.mpr
    intro hi
    obtain ⟨v,hv,hvi⟩ := (mem i).mp hi
    exact bad ⟨v,hv,r,hr,i,hvi,h⟩
  have hi := hall_bound A hm.1 (by omega) T _ ndT (outside_nd C) away
  have size := partition.length_eq
  rw [List.length_append,List.length_finRange] at size
  have eq : S.length = C.length := by
    have := outside_length C ndC
    omega
  exact no_block hm budget hk (per_pos A hm.1 (by omega)) ndS ndC eq
    (fun r hr i e => Nat.eq_zero_of_not_pos (fun h => e (cover r hr i h))) hu out

end Minc
