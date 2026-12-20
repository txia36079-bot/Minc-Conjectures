import SharedBand

namespace Minc
variable {n k : Nat} {A : Matrix n}

private theorem supported_cell (ha : Regular A k) (hk : 0 < k) (hn : 0 < n) :
    ∃ u i, 0 < A u i := by
  let u : Fin n := ⟨0,hn⟩
  refine ⟨u, ?_⟩
  apply Classical.byContradiction
  intro bad
  have z (i : Fin n) : A u i = 0 := Nat.eq_zero_of_not_pos (fun h => bad ⟨i,h⟩)
  have zero (xs : List (Fin n)) : (xs.map (A u)).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons,List.sum_cons,z,ih]
  have := zero (List.finRange n)
  rw [ha.1] at this
  omega

private theorem largest_on {ι : Type} (xs : List ι) (p : ι → Prop)
    (f : ι → Nat) (start : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y ∈ xs, p y → f y ≤ f x := by
  classical
  induction xs with
  | nil =>
    obtain ⟨x,hx⟩ := start
    exact ⟨x,hx,by simp⟩
  | cons a xs ih =>
    obtain ⟨x,hx,bound⟩ := ih
    by_cases h : p a ∧ f x < f a
    · refine ⟨a,h.1,?_⟩
      intro y hy py
      rcases List.mem_cons.mp hy with e|m
      · subst y; exact Nat.le_refl _
      · exact Nat.le_trans (bound y m py) (Nat.le_of_lt h.2)
    · refine ⟨x,hx,?_⟩
      intro y hy py
      rcases List.mem_cons.mp hy with e|m
      · subst y
        exact Nat.le_of_not_lt fun lt => h ⟨py,lt⟩
      · exact bound y m py

/-- A positive-degree regular matrix attains its maximal absolute
first-minor deviation at a supported entry. -/
theorem support_extreme (ha : Regular A k) (hk : 0 < k) (hn : 0 < n) :
    ∃ (u i : Fin n) (b : Int), 0 < A u i ∧ 0 ≤ b ∧ SupportBand A k b ∧
      ((k:Int)*minor A [u] [i] = (per A:Int)+b ∨
       (k:Int)*minor A [u] [i] = (per A:Int)-b) := by
  let p := fun x : Fin n × Fin n => 0 < A x.1 x.2
  let f := fun x : Fin n × Fin n => ((k:Int)*minor A [x.1] [x.2] - per A).natAbs
  let cells := (List.finRange n).flatMap fun r => (List.finRange n).map fun j => (r,j)
  obtain ⟨v,j,hv⟩ := supported_cell ha hk hn
  obtain ⟨⟨u,i⟩,hpos,hmax⟩ := largest_on cells p f ⟨(v,j),hv⟩
  refine ⟨u,i,(f (u,i) : Int),hpos,Int.ofNat_nonneg _,?_,?_⟩
  · intro r c hrc
    have mem : (r,c) ∈ cells := List.mem_flatMap.mpr
      ⟨r,Laplace.member r,List.mem_map.mpr ⟨c,Laplace.member c,rfl⟩⟩
    have h := hmax (r,c) mem hrc
    dsimp only [f] at h ⊢
    omega
  · dsimp only [f]
    omega

end Minc
