import Model
import Laplace

namespace Minc
variable {n k ℓ : Nat} {A : Matrix n}

private theorem take_term (xs : List (Fin n)) (f : Fin n → Nat) (r : Fin n) (hr : r ∈ xs) :
    (xs.map f).sum = f r + ((xs.erase r).map f).sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases h : a = r
    · subst a; simp
    rw [List.erase_cons_tail (by simpa using h), List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, ih ((List.mem_cons.mp hr).resolve_left (Ne.symm h)),
      Nat.add_left_comm]

private theorem submass (xs ys : List (Fin n)) (f : Fin n → Nat)
    (nd : xs.Nodup) (sub : xs ⊆ ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,take_term ys f a (sub (by simp))]
    apply Nat.add_le_add_left
    apply ih _ nd'
    intro b hb
    have ne : b ≠ a := fun e => no (e ▸ hb)
    exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem a hb))

private theorem below_mean (xs : List (Fin n)) (f : Fin n → Nat)
    (p : 0 < xs.length) : ∃ x ∈ xs, xs.length * f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases h : 0 < xs.length
    · obtain ⟨x,hx,le⟩ := ih h
      rw [List.length_cons,List.map_cons,List.sum_cons]
      by_cases e : f x ≤ f a
      · refine ⟨x,List.mem_cons_of_mem a hx,?_⟩
        rw [Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add e le
      · refine ⟨a,by simp,?_⟩
        rw [Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) le) _
    · have z : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      exact ⟨a,by simp,by simp⟩

/-- One row among ℓ distinct candidates uses no more than k/ℓ copies
of any specified column. -/
theorem sparse_candidate (ha : Regular A k) (rows : List (Fin n)) (nd : rows.Nodup)
    (len : rows.length = ℓ) (pos : 0 < ℓ) (i : Fin n) :
    ∃ s ∈ rows, ℓ * A s i ≤ k := by
  obtain ⟨s,hs,h⟩ := below_mean rows (fun r => A r i) (by omega)
  rw [len] at h
  have g := submass rows (List.finRange n) (fun r => A r i) nd (fun r _ => Laplace.member r)
  rw [ha.2 i] at g
  exact ⟨s,hs,Nat.le_trans h g⟩

/-- If the designated row is absent, replace the head with it. -/
theorem include_candidate {ι : Type} (rows : List ι) (nd : rows.Nodup)
    (len : rows.length = ℓ) (pos : 0 < ℓ) (p : ι → Prop) (u : ι)
    (h : ∀ v ∈ rows, p v) (hu : p u) :
    ∃ xs : List ι, xs.Nodup ∧ xs.length = ℓ ∧ u ∈ xs ∧ ∀ v ∈ xs, p v := by
  by_cases mem : u ∈ rows
  · exact ⟨rows,nd,len,mem,h⟩
  cases rows with
  | nil => simp at len; omega
  | cons a xs =>
    have no : u ∉ xs := fun m => mem (List.mem_cons_of_mem a m)
    refine ⟨u :: xs,List.nodup_cons.mpr ⟨no,(List.nodup_cons.mp nd).2⟩,len,by simp,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with e | m
    · exact e.symm ▸ hu
    · exact h v (List.mem_cons_of_mem a m)

end Minc
