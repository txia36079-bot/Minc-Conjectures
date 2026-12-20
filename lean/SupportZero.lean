import Mixed

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u i : Fin n}

/-- A repeated entry forces the presence of a zero in its column. -/
theorem Regular.column_zero (ha : Regular A k) (hn : k ≤ n) (hui : 2 ≤ A u i) :
    ∃ s, A s i = 0 := by
  apply Classical.byContradiction
  intro bad
  have pos (r : Fin n) : 1 ≤ A r i := Nat.pos_of_ne_zero (fun e => bad ⟨r,e⟩)
  have lower := Hall.lower ((List.finRange n).erase u) (fun r => A r i) (fun r _ => pos r)
  rw [List.length_erase_of_mem (Laplace.member u), List.length_finRange,Nat.mul_one] at lower
  have col := ha.2 i
  rw [Column.take_out _ u (Laplace.member u)] at col
  omega

/-- Apply support connectivity to the partition into rows that meet
column i and those that miss it. -/
theorem LocalMinimum.near_zero (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*2 ≤ k) (hui : 2 ≤ A u i) :
    ∃ s t j, A s i = 0 ∧ 0 < A t i ∧ 0 < A s j ∧ 0 < A t j := by
  obtain ⟨r,hr⟩ := hm.1.column_zero hn hui
  let p := fun t => decide (0 < A t i)
  let S := (List.finRange n).filter p
  let T := (List.finRange n).filter (fun t => !p t)
  have part : (S ++ T).Perm (List.finRange n) := List.filter_append_perm p _
  have hu : u ∈ S := by simp [S,p,Laplace.member]; omega
  have hr' : r ∈ T := by simp [T,p,Laplace.member,hr]
  have hs : S ≠ [] := by intro e; rw [e] at hu; contradiction
  have ht : T ≠ [] := by intro e; rw [e] at hr'; contradiction
  obtain ⟨t,h₁,s,h₂,j,htj,hsj⟩ := hm.mixed budget hk part hs ht
  have hti : 0 < A t i := by simpa [S,p,Laplace.member] using h₁
  have hsi : A s i = 0 := by simpa [T,p,Laplace.member] using h₂
  exact ⟨s,t,j,hsi,hti,hsj,htj⟩

/-- A local minimum with degree at least two cannot concentrate a full
row in one entry. The mixed column gives a second positive entry. -/
theorem LocalMinimum.entry_lt_degree (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (hn : k ≤ n) (budget : q*2 ≤ k) (u i : Fin n) : A u i < k := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨s,t,j,hsi,hti,hsj,htj⟩ := hm.near_zero hk hn budget (Nat.le_trans hk bad)
  have eq : t = u := by
    apply Classical.byContradiction
    intro ne
    have ht := (List.mem_erase_of_ne ne).mpr (Laplace.member t)
    have col := hm.1.2 i
    rw [Column.take_out _ u (Laplace.member u),Column.take_out _ t ht] at col
    omega
  subst t
  have ne : j ≠ i := by intro e; subst j; omega
  have hj := (List.mem_erase_of_ne ne).mpr (Laplace.member j)
  have row := hm.1.1 u
  rw [Column.take_out _ i (Laplace.member i),Column.take_out _ j hj] at row
  omega

end Minc
