import Model

namespace Minc
variable {n : Nat}

namespace Column
variable {ι : Type}

theorem range_nodup (m : Nat) : (List.finRange m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij e
  rw [List.getElem_finRange, List.getElem_finRange] at e
  exact Nat.ne_of_lt hij (congrArg Fin.val e)

theorem range_mem (i : Fin n) : i ∈ List.finRange n := by
  refine List.mem_iff_getElem.mpr ⟨i.val, by simp, ?_⟩
  rw [List.getElem_finRange]
  rfl

theorem take_out (xs : List (Fin n)) (i : Fin n) (hi : i ∈ xs) (f : Fin n → Nat) :
    (xs.map f).sum = f i + ((xs.erase i).map f).sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : x = i
    · subst x
      simp
    · have hx := (List.mem_cons.mp hi).resolve_left (Ne.symm e)
      rw [List.erase_cons_tail (by simpa using e), List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih hx, Nat.add_left_comm]

theorem add (xs : List ι) (f g : ι → Nat) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem scale (a : Nat) (xs : List ι) (f : ι → Nat) :
    a * (xs.map f).sum = (xs.map (fun i => a * f i)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

theorem exchange (xs ys : List ι) (f : ι → ι → Nat) :
    (xs.map (fun i => (ys.map (f i)).sum)).sum =
    (ys.map (fun j => (xs.map (fun i => f i j)).sum)).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa using ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, add, ih]

end Column

/-- Expand on a specified column. For the first row we either take this
column immediately or use the induction hypothesis on the remaining rows. -/
theorem expand_column (A : Matrix n) (rs cs : List (Fin n)) (j : Fin n)
    (hr : rs.Nodup) (hc : cs.Nodup) (hj : j ∈ cs) :
    expand A rs cs = (rs.map fun r => A r j * expand A (rs.erase r) (cs.erase j)).sum := by
  induction rs generalizing cs with
  | nil =>
    cases cs with
    | nil => contradiction
    | cons => rfl
  | cons u rs ih =>
    obtain ⟨hu,hr'⟩ := List.nodup_cons.mp hr
    rw [expand, Column.take_out cs j hj, List.map_cons, List.sum_cons, List.erase_cons_head]
    apply congrArg (Nat.add (A u j * expand A rs (cs.erase j)))
    let F := fun i r => A u i * (A r j * expand A (rs.erase r) ((cs.erase i).erase j))
    refine Eq.trans ?_ (Eq.trans (Column.exchange (cs.erase j) rs F) ?_)
    · apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      have ne : j ≠ i := by
        rintro rfl
        exact hc.not_mem_erase hi
      rw [ih _ hr' (hc.erase i) ((List.mem_erase_of_ne ne).mpr hj), Column.scale]
    · apply congrArg List.sum
      apply List.map_congr_left
      intro r h
      have ne : u ≠ r := fun e => hu (e ▸ h)
      rw [List.erase_cons_tail (by simpa using ne), expand, Column.scale]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      unfold F
      rw [List.erase_comm i j, Nat.mul_left_comm]

theorem column_laplace (A : Matrix n) (j : Fin n) :
    per A = ((List.finRange n).map fun r => A r j * minor A [r] [j]).sum := by
  have d := Column.range_nodup n
  simpa only [per, minor, d.erase_eq_filter, List.contains_cons, List.contains_nil,
    Bool.or_false, bne] using expand_column A _ _ j d d (Column.range_mem j)

end Minc
