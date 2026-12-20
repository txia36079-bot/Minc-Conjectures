import Laplace

namespace Minc
variable {n : Nat} {A : Matrix n} {R C rs cs : List (Fin n)} {s i : Fin n}

private theorem map_sum_zero {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,h a (by simp),Nat.zero_add]
    exact ih (fun b hb => h b (by simp [hb]))

/-- If more distinct rows than available columns are confined to a block,
every term of the permanent expansion vanishes. -/
theorem expand_zero_of_deficiency (hr : R.Nodup) (hcs : cs.Nodup)
    (hsub : ∀ r ∈ R, r ∈ rs) (hlen : C.length < R.length)
    (hz : ∀ r ∈ R, ∀ c ∈ cs, c ∉ C → A r c = 0) : expand A rs cs = 0 := by
  induction R generalizing C rs cs with
  | nil => simp at hlen
  | cons a R ih =>
    obtain ⟨ha,hR⟩ := List.nodup_cons.mp hr
    rw [expand_row A rs cs a (hsub a (by simp)) hcs]
    apply map_sum_zero
    intro j hj
    by_cases e : j ∈ C
    · have sub (r : Fin n) (h : r ∈ R) : r ∈ rs.erase a :=
        (List.mem_erase_of_ne (show r ≠ a from fun eq => ha (eq ▸ h))).mpr
          (hsub r (by simp [h]))
      have len : (C.erase j).length < R.length := by
        rw [List.length_erase_of_mem e]
        rw [List.length_cons] at hlen
        have pos := List.length_pos_of_mem e
        omega
      have zero (r : Fin n) (h : r ∈ R) (c : Fin n) (m : c ∈ cs.erase j)
          (bad : c ∉ C.erase j) : A r c = 0 := by
        have ne : c ≠ j := fun eq => hcs.not_mem_erase (eq ▸ m)
        exact hz r (by simp [h]) c (List.mem_of_mem_erase m)
          (fun hc => bad ((List.mem_erase_of_ne ne).mpr hc))
      rw [ih hR (hcs.erase j) sub len zero,Nat.mul_zero]
    · rw [hz a (by simp) j hj e,Nat.zero_mul]

/-- Removing an external row and an internal column creates a Hall deficiency. -/
theorem minor_zero_of_block (hr : R.Nodup) (_hc : C.Nodup)
    (hlen : R.length = C.length)
    (hz : ∀ r ∈ R, ∀ c, c ∉ C → A r c = 0) (hs : s ∉ R) (hi : i ∈ C) :
    minor A [s] [i] = 0 := by
  have eq : minor A [s] [i] =
      expand A ((List.finRange n).erase s) ((List.finRange n).erase i) := by
    simp only [minor, (range_nd n).erase_eq_filter, List.contains_cons, List.contains_nil,
      Bool.or_false]
    rfl
  rw [eq]
  apply expand_zero_of_deficiency (C := C.erase i) hr ((range_nd n).erase i)
  · intro r h
    exact (List.mem_erase_of_ne (show r ≠ s from fun e => hs (e ▸ h))).mpr
      (Laplace.member r)
  · rw [List.length_erase_of_mem hi,hlen]
    have pos := List.length_pos_of_mem hi
    omega
  · intro r h c m bad
    have ne : c ≠ i := fun eq => (range_nd n).not_mem_erase (eq ▸ m)
    exact hz r h c (fun hm => bad ((List.mem_erase_of_ne ne).mpr hm))

end Minc
