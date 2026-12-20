import Column

namespace Minc
variable {n k : Nat}

namespace Hall
/-- If every positive term of a sum occurs in the second list, then
the second sum is at least as large. Only the first list must be simple. -/
theorem cover (f : Fin n → Nat) (xs ys : List (Fin n)) (hx : xs.Nodup)
    (h : ∀ i ∈ xs, 0 < f i → i ∈ ys) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp hx
    have tail (i) (hi : i ∈ xs) := h i (List.mem_cons_of_mem x hi)
    rw [List.map_cons, List.sum_cons]
    by_cases hp : 0 < f x
    · rw [Column.take_out ys x (h x (by simp) hp)]
      apply Nat.add_le_add_left
      apply ih _ nd
      intro i hi pos
      have ne : i ≠ x := fun e => out (e ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (tail i hi pos)
    · have := ih ys nd tail
      omega

theorem lower (xs : List (Fin n)) (f : Fin n → Nat)
    (h : ∀ i ∈ xs, k ≤ f i) : xs.length * k ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons, Nat.add_comm]
    exact Nat.add_le_add (h x (by simp)) (ih fun i hi => h i (List.mem_cons_of_mem x hi))

theorem upper (xs : List (Fin n)) (f : Fin n → Nat)
    (h : ∀ i ∈ xs, f i ≤ k) : (xs.map f).sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons, Nat.add_comm]
    exact Nat.add_le_add (ih fun i hi => h i (List.mem_cons_of_mem x hi)) (h x (by simp))

end Hall

/-- Double-count edges with multiplicity. The row set sends k edges per
row to T, and the column set receives at most k per column from S. -/
theorem hall_bound (A : Matrix n) (ha : Regular A k) (hk : 0 < k)
    (S T : List (Fin n)) (hs : S.Nodup) (_ht : T.Nodup)
    (edge : ∀ i ∈ S, ∀ j, 0 < A i j → j ∈ T) : S.length ≤ T.length := by
  apply Nat.le_of_mul_le_mul_right _ hk
  calc
    S.length * k ≤ (S.map (fun i => (T.map (A i)).sum)).sum := by
      apply Hall.lower
      intro i hi
      rw [← ha.1 i]
      exact Hall.cover (A i) _ _ (Column.range_nodup _) (fun j _ => edge i hi j)
    _ = (T.map (fun j => (S.map (fun i => A i j)).sum)).sum := Column.exchange S T A
    _ ≤ T.length * k := by
      apply Hall.upper
      intro j _
      rw [← ha.2 j]
      exact Hall.cover _ _ _ hs (fun i _ _ => Column.range_mem i)

/-- Deleting a positive entry's row and column preserves Hall's condition.
The missing column receives strictly less than k from S because the
deleted row contributes a positive amount. -/
theorem hall_minor_bound (A : Matrix n) (ha : Regular A k) (u i : Fin n)
    (pos : 0 < A u i) (S T : List (Fin n)) (hs : S.Nodup) (out : u ∉ S)
    (edge : ∀ r ∈ S, ∀ j, j ≠ i → 0 < A r j → j ∈ T) : S.length ≤ T.length := by
  let incoming := fun j => (S.map fun r => A r j).sum
  have cap (j) : incoming j ≤ k := by
    rw [← ha.2 j]
    exact Hall.cover _ _ _ hs (fun r _ _ => Column.range_mem r)
  have lost : A u i + incoming i ≤ k := by
    rw [← ha.2 i]
    exact Hall.cover (fun r => A r i) (u :: S) _ (List.nodup_cons.mpr ⟨out,hs⟩)
      (fun r _ _ => Column.range_mem r)
  have all : S.length * k ≤ incoming i + (T.map incoming).sum := by
    change S.length * k ≤ ((i :: T).map incoming).sum
    rw [← Column.exchange S (i :: T) A]
    apply Hall.lower
    intro r hr
    rw [← ha.1 r]
    apply Hall.cover _ _ _ (Column.range_nodup _)
    intro j _ hp
    by_cases e : j = i
    · exact List.mem_cons.mpr (Or.inl e)
    exact List.mem_cons_of_mem i (edge r hr j e hp)
  have bound := Hall.upper T incoming (fun j _ => cap j)
  apply Nat.le_of_not_lt
  intro bad
  have h := Nat.mul_le_mul_right k (show T.length + 1 ≤ S.length from bad)
  rw [Nat.succ_mul] at h
  omega

end Minc
