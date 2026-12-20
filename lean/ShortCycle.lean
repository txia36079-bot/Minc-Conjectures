import Std

/-! The short crossing cycle on page 3. A maximum closed outdegree vertex
reaches every other vertex in at most two steps. Apply the outgoing-edge
hypothesis to the opposite side together with all its direct successors. -/
namespace Minc.Digraph
variable {n : Nat}

def Two (E : Fin n → Fin n → Prop) (i j : Fin n) :=
  E i j ∨ ∃ k, E i k ∧ E k j

private theorem inRange (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simp
  simpa [List.getElem_finRange] using List.getElem_mem h

private theorem maximal {α : Type} (f : α → Nat) (seed : α) (xs : List α) :
    ∃ k, ∀ j ∈ xs, f j ≤ f k := by
  induction xs with
  | nil => exact ⟨seed, by simp⟩
  | cons x xs ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases e : f x ≤ f k
    · exact ⟨k, fun j hj => (List.mem_cons.mp hj).elim
        (fun h => h.symm ▸ e) (hk j)⟩
    · refine ⟨x, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_trans (hk j h) (Nat.le_of_not_le e)

private theorem nested {α : Type} (f g : α → Bool) (h : ∀ x, f x = true → g x = true)
    (xs : List α) : (xs.filter f).Sublist (xs.filter g) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    cases e : f x with
    | true =>
      simp only [List.filter_cons, e, h x e, if_true]
      exact .cons₂ x ih
    | false =>
      cases eg : g x <;> simp only [List.filter_cons, e, eg, Bool.false_eq_true, if_false, if_true]
      · exact ih
      · exact .cons x ih

theorem king (E : Fin n → Fin n → Prop)
    (semi : ∀ i j, i ≠ j → E i j ∨ E j i) (seed : Fin n) :
    ∃ k, ∀ j, k ≠ j → Two E k j := by
  classical
  let nb := fun i j => decide (i = j ∨ E i j)
  let out := fun i => (List.finRange n).filter (nb i)
  obtain ⟨k, hk⟩ := maximal (fun i => (out i).length) seed (List.finRange n)
  refine ⟨k, ?_⟩
  intro j ne
  apply Classical.byContradiction
  intro bad
  have jk : E j k := (semi k j ne).resolve_left (fun h => bad (.inl h))
  have sub : (out k).Sublist (out j) := by
    apply nested
    intro x hx
    apply decide_eq_true
    rcases of_decide_eq_true hx with rfl | ex
    · exact .inr jk
    by_cases e : j = x
    · exact .inl e
    exact .inr ((semi j x e).resolve_right (fun h => bad (.inr ⟨x, ex, h⟩)))
  have eq : out k = out j := sub.eq_of_length_le (hk j (inRange j))
  have hj : j ∈ out k := by
    rw [eq]
    exact List.mem_filter.mpr ⟨inRange _, decide_eq_true (.inl rfl)⟩
  exact bad (.inl ((of_decide_eq_true (List.mem_filter.mp hj).2).resolve_left ne))

theorem short_cycle (E : Fin n → Fin n → Prop)
    (semi : ∀ i j, i ≠ j → E i j ∨ E j i)
    (outgoing : ∀ p : Fin n → Bool, (∃ i, p i = true) → (∃ j, p j = false) →
      ∃ i j, p i = true ∧ p j = false ∧ E i j)
    (p : Fin n → Bool) (hp : ∃ i, p i = true) (hq : ∃ j, p j = false) :
    ∃ i j, p i = true ∧ p j = false ∧ Two E i j ∧ Two E j i := by
  classical
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  obtain ⟨k, hk⟩ := king E semi u
  suffices ∃ a b, p a ≠ p b ∧ Two E a b ∧ Two E b a by
    obtain ⟨a,b,ne,ab,ba⟩ := this
    cases ea : p a <;> cases eb : p b
    · exact False.elim (ne (ea.trans eb.symm))
    · exact ⟨b,a,eb,ea,ba,ab⟩
    · exact ⟨a,b,ea,eb,ab,ba⟩
    · exact False.elim (ne (ea.trans eb.symm))
  by_cases h : ∃ y, p y ≠ p k ∧ E y k
  · obtain ⟨y,ne,e⟩ := h
    exact ⟨y,k,ne,.inl e,hk y (fun eq => ne (congrArg p eq.symm))⟩
  let q := fun z => decide (p z ≠ p k ∨ ∃ y, p y ≠ p k ∧ E y z)
  have qk : q k = false := by simp [q,h]
  have nonempty : ∃ z, q z = true := by
    cases e : p k with
    | true => exact ⟨v, decide_eq_true (.inl (by simp [hv,e]))⟩
    | false => exact ⟨u, decide_eq_true (.inl (by simp [hu,e]))⟩
  obtain ⟨i,j,hi,hj,ij⟩ := outgoing q nonempty ⟨k,qk⟩
  have nj := of_decide_eq_false hj
  have same : p j = p k := Classical.byContradiction (fun ne => nj (.inl ne))
  obtain ⟨y,hy,yi⟩ := (of_decide_eq_true hi).resolve_left (fun ne => nj (.inr ⟨i,ne,ij⟩))
  have diff : p y ≠ p j := fun eq => hy (eq.trans same)
  have jy := (semi j y (fun eq => diff (congrArg p eq.symm))).resolve_right
    (fun yj => nj (.inr ⟨y,hy,yj⟩))
  exact ⟨y,j,diff,.inr ⟨i,yi,ij⟩,.inl jy⟩

end Minc.Digraph
