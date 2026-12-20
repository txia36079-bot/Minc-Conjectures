import Laplace
import HallBound

/-!
A finite Hall argument directly on the recursive permanent. Choose a
nonempty tight pair of smallest row size, then match one of its rows.
If deleting the edge broke Hall, a second tight pair would contain the
chosen column but omit the chosen row. Its intersection with the first
pair would be nonempty and smaller.
-/
namespace Minc.Matching

variable {n : Nat}
abbrev Test (n : Nat) := Fin n → Bool

def size (xs : List (Fin n)) (p : Test n) := (xs.filter p).length

def Closed (A : Matrix n) (rs cs : List (Fin n)) (p q : Test n) : Prop :=
  ∀ i ∈ rs, p i = true → ∀ j ∈ cs, 0 < A i j → q j = true

def Hall (A : Matrix n) (rs cs : List (Fin n)) : Prop :=
  ∀ p q, Closed A rs cs p q → size rs p ≤ size cs q

def Tight (A : Matrix n) (rs cs : List (Fin n)) (p q : Test n) : Prop :=
  Closed A rs cs p q ∧ size rs p = size cs q

private theorem minimize (P : Nat → Prop) (x : Nat) (hx : P x) :
    ∃ m, P m ∧ ∀ t, P t → m ≤ t := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : ∃ t, P t ∧ t < x
    · obtain ⟨t, ht, lt⟩ := h
      exact ih t lt ht
    · exact ⟨x, hx, fun t ht => Nat.le_of_not_lt fun lt => h ⟨t, ht, lt⟩⟩

theorem minimal_tight (A : Matrix n) (rs cs : List (Fin n))
    (he : rs.length = cs.length) (hpos : 0 < rs.length) :
    ∃ p q, Tight A rs cs p q ∧ 0 < size rs p ∧
      ∀ u v, Tight A rs cs u v → 0 < size rs u → size rs p ≤ size rs u := by
  let P := fun m => ∃ p q, Tight A rs cs p q ∧ 0 < size rs p ∧ size rs p = m
  have ex : P rs.length := by
    have h (xs : List (Fin n)) : size xs (fun _ => true) = xs.length := by
      unfold size
      rw [List.filter_eq_self.mpr (by intros; rfl)]
    refine ⟨fun _ => true, fun _ => true, ⟨fun _ _ _ _ _ _ => rfl, ?_⟩, ?_, ?_⟩ <;>
      simp only [h, ← he, hpos]
  obtain ⟨m, ⟨p, q, ht, hp, hm⟩, hmin⟩ := minimize P _ ex
  exact ⟨p, q, ht, hp, fun u v hu hv => hm ▸ hmin _ ⟨u,v,hu,hv,rfl⟩⟩

theorem inclusion (xs : List (Fin n)) (p q : Test n) :
    size xs (fun i => p i && q i) + size xs (fun i => p i || q i) =
    size xs p + size xs q := by
  unfold size
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases hp : p i <;> cases hq : q i <;> simp [hp,hq] <;> omega

theorem intersect (A : Matrix n) (rs cs : List (Fin n)) (hh : Hall A rs cs)
    (p q u v : Test n) (h : Tight A rs cs p q) (g : Tight A rs cs u v) :
    Tight A rs cs (fun i => p i && u i) (fun j => q j && v j) := by
  have hi : Closed A rs cs (fun i => p i && u i) (fun j => q j && v j) := by
    intro i hi hpu j hj a
    obtain ⟨hp,hu⟩ := Bool.and_eq_true _ _ |>.mp hpu
    exact (Bool.and_eq_true _ _).mpr ⟨h.1 i hi hp j hj a, g.1 i hi hu j hj a⟩
  have hu : Closed A rs cs (fun i => p i || u i) (fun j => q j || v j) := by
    intro i hi hpu j hj a
    apply (Bool.or_eq_true _ _).mpr
    rcases (Bool.or_eq_true _ _).mp hpu with hp | hu
    · exact Or.inl (h.1 i hi hp j hj a)
    · exact Or.inr (g.1 i hi hu j hj a)
  refine ⟨hi, ?_⟩
  have a := hh _ _ hi
  have b := hh _ _ hu
  have c := inclusion rs p u
  have d := inclusion cs q v
  have e := h.2
  have f := g.2
  omega

theorem size_erase (xs : List (Fin n)) (i : Fin n) (hi : i ∈ xs) (p : Test n) :
    size xs p = size (xs.erase i) p + (if p i then 1 else 0) := by
  unfold size
  rw [← List.erase_filter]
  by_cases e : p i = true
  · have h := List.mem_filter.mpr ⟨hi, e⟩
    rw [List.length_erase_of_mem h, if_pos e]
    have hp := List.length_pos_of_mem h
    omega
  · have h : i ∉ xs.filter p := fun h => e (List.mem_filter.mp h).2
    rw [List.erase_of_not_mem h, if_neg e, Nat.add_zero]

theorem strict (xs : List (Fin n)) (i : Fin n) (hi : i ∈ xs)
    (p u : Test n) (hp : p i = true) (hu : u i = false) :
    size xs (fun x => p x && u x) < size xs p := by
  rw [size_erase xs i hi _, size_erase xs i hi p]
  simp only [hp, hu, Bool.and_false, if_true, if_false, Nat.add_zero]
  unfold size
  rw [show (fun x => p x && u x) = (fun x => u x && p x) by funext x; exact Bool.and_comm _ _]
  rw [← List.filter_filter]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem choose_column (A : Matrix n) (rs cs : List (Fin n)) (hh : Hall A rs cs)
    (i : Fin n) (hi : i ∈ rs) : ∃ j ∈ cs, 0 < A i j := by
  apply Classical.byContradiction
  intro no
  have h : Closed A rs cs (fun x => x == i) (fun _ => false) := by
    intro x _ e j hj a
    have hxi : x = i := by simpa using e
    subst x
    exact False.elim (no ⟨j,hj,a⟩)
  have hl := hh _ _ h
  have hp : 0 < size rs (fun x => x == i) :=
    List.length_filter_pos_iff.mpr ⟨i,hi,by simp⟩
  have hz : size cs (fun _ => false) = 0 := by
    unfold size
    rw [List.filter_eq_nil_iff.mpr (by simp)]
    rfl
  omega

theorem safe_edge (A : Matrix n) (rs cs : List (Fin n))
    (hr : rs.Nodup) (hc : cs.Nodup) (he : rs.length = cs.length)
    (hpos : 0 < rs.length) (hh : Hall A rs cs) :
    ∃ i ∈ rs, ∃ j ∈ cs, 0 < A i j ∧ Hall A (rs.erase i) (cs.erase j) := by
  obtain ⟨p,q,ht,hp,hmin⟩ := minimal_tight A rs cs he hpos
  obtain ⟨i,hi,hpi⟩ := List.length_filter_pos_iff.mp hp
  obtain ⟨j,hj,a⟩ := choose_column A rs cs hh i hi
  have hqj := ht.1 i hi hpi j hj a
  refine ⟨i,hi,j,hj,a,?_⟩
  intro f g closed
  let u := fun x => f x && x != i
  let v := fun y => g y || y == j
  have ui : u i = false := by simp [u]
  have vj : v j = true := by simp [v]
  have hu : size rs u = size (rs.erase i) f := by
    unfold size
    rw [hr.erase_eq_filter, List.filter_filter]
  have hv : size cs v = size (cs.erase j) g + 1 := by
    rw [size_erase cs j hj v, if_pos vj]
    unfold size
    congr 2
    apply List.filter_congr
    intro y hy
    simp [v, (hc.mem_erase_iff.mp hy).1]
  have cl : Closed A rs cs u v := by
    intro x hx ux y hy hxy
    have hux : f x = true ∧ x ≠ i := by simpa [u] using ux
    by_cases e : y = j
    · exact e.symm ▸ vj
    · have gy := closed x (hr.mem_erase_iff.mpr ⟨hux.2,hx⟩) hux.1 y
        (hc.mem_erase_iff.mpr ⟨e,hy⟩) hxy
      simp [v, gy]
  have le := hh u v cl
  apply Nat.le_of_not_lt
  intro bad
  have tg : Tight A rs cs u v := ⟨cl,by omega⟩
  have inter := intersect A rs cs hh p q u v ht tg
  have pos : 0 < size cs (fun y => q y && v y) :=
    List.length_filter_pos_iff.mpr ⟨j,hj,by simp [hqj,vj]⟩
  rw [← inter.2] at pos
  exact Nat.not_le_of_lt (strict rs i hi p u hpi ui) (hmin _ _ inter pos)

private theorem positive_sum (xs : List Nat) (x : Nat) (h : x ∈ xs) (hp : 0 < x) :
    0 < xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e | h'
    · omega
    · have := ih h'
      omega

theorem positive (A : Matrix n) (rs cs : List (Fin n)) (hr : rs.Nodup)
    (hc : cs.Nodup) (he : rs.length = cs.length) (hh : Hall A rs cs) :
    0 < expand A rs cs := by
  by_cases hz : rs.length = 0
  · have hcs := List.length_eq_zero_iff.mp (he.symm.trans hz)
    rw [hcs,List.length_eq_zero_iff.mp hz]
    simp [expand]
  have hpos : 0 < rs.length := by omega
  obtain ⟨i, hi, j, hj, a, rest⟩ := safe_edge A rs cs hr hc he hpos hh
  have eq : (rs.erase i).length = (cs.erase j).length := by
    rw [List.length_erase_of_mem hi, List.length_erase_of_mem hj, he]
  have hp := positive A _ _ (hr.erase i) (hc.erase j) eq rest
  rw [expand_row A _ _ i hi hc]
  exact positive_sum _ _ (List.mem_map_of_mem hj) (Nat.mul_pos a hp)
termination_by rs.length
decreasing_by rw [List.length_erase_of_mem hi]; omega

end Minc.Matching

namespace Minc
variable {n k : Nat}

/-- Hall's sufficient condition on a square submatrix. -/
theorem expand_pos (A : Matrix n) (rs cs : List (Fin n)) (hr : rs.Nodup)
    (hc : cs.Nodup) (he : rs.length = cs.length)
    (bound : ∀ S T : List (Fin n), S.Nodup → T.Nodup → S ⊆ rs → T ⊆ cs →
      (∀ i ∈ S, ∀ j ∈ cs, 0 < A i j → j ∈ T) → S.length ≤ T.length) :
    0 < expand A rs cs := by
  apply Matching.positive A rs cs hr hc he
  intro p q cl
  apply bound (rs.filter p) (cs.filter q) (List.filter_sublist.nodup hr)
    (List.filter_sublist.nodup hc) List.filter_sublist.subset List.filter_sublist.subset
  intro i hi j hj edge
  obtain ⟨mem, hp⟩ := List.mem_filter.mp hi
  exact List.mem_filter.mpr ⟨hj, cl i mem hp j hj edge⟩

theorem per_pos (A : Matrix n) (ha : Regular A k) (hk : 0 < k) : 0 < per A := by
  apply expand_pos A _ _ (range_nd n) (range_nd n) rfl
  intro S T hs ht _ _ edge
  exact hall_bound A ha hk S T hs ht (fun i hi j => edge i hi j (Laplace.member j))

end Minc
