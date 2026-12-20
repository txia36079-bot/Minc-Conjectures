import TwoPoint
namespace Minc
variable {n ℓ : Nat} {B : Matrix n} {U V : List (Fin n)} {a b : Fin n}

theorem expand_perm (B : Matrix n) {xs ys : List (Fin n)} (p : xs.Perm ys)
    (cs : List (Fin n)) (hc : cs.Nodup) : expand B xs cs = expand B ys cs := by
  induction p generalizing cs with
  | nil => rfl
  | cons i p ih =>
    rw [expand,expand]
    congr 2
    funext j
    rw [ih _ (hc.erase j)]
  | swap i j xs =>
    by_cases e : i = j
    · subst j; rfl
    rw [expand_row B _ cs i (by simp) hc,expand]
    simp [e,Ne.symm e]
  | trans _ _ ih ig => exact (ih cs hc).trans (ig cs hc)

theorem rest_perm (X : List (Fin n)) (nd : X.Nodup) :
    (List.finRange n).Perm (X ++ (List.finRange n).filter (fun i => !X.contains i)) := by
  apply List.perm_iff_count.mpr
  intro i
  have one (xs : List (Fin n)) (h : xs.Nodup) (hi : i ∈ xs) : xs.count i = 1 := by
    rw [(List.perm_cons_erase hi).count_eq i,List.count_cons,
      List.count_eq_zero_of_not_mem h.not_mem_erase]
    simp
  rw [count_finRange_once,List.count_append]
  by_cases hi : i ∈ X
  · rw [one X nd hi,List.count_eq_zero_of_not_mem (by simp [hi])]
  · rw [List.count_eq_zero_of_not_mem hi,one _ ((range_nd n).filter _) (by simp [hi,Laplace.member])]

private theorem replace_group (U : List (Fin n)) (a : Fin n) (h : ∀ i ∈ U, B i = B a)
    (xs ys cs : List (Fin n)) :
    expand B (xs ++ U ++ ys) cs = expand B (xs ++ List.replicate U.length a ++ ys) cs := by
  induction xs generalizing cs with
  | cons i xs ih =>
    simp only [List.cons_append,expand,ih]
  | nil =>
    simp only [List.nil_append]
    induction U generalizing cs with
    | nil => rfl
    | cons i U ih =>
      have hs : ∀ j ∈ U, B j = B a := fun j hj => h j (by simp [hj])
      simp only [List.length_cons,List.replicate_succ,List.cons_append,expand,h i (by simp),ih hs]

private theorem both (U V : List (Fin n)) (a b : Fin n) (u : ∀ i ∈ U, B i = B a)
    (v : ∀ i ∈ V, B i = B b) (rs cs : List (Fin n)) :
    expand B (U++V++rs) cs =
      expand B (List.replicate U.length a ++ List.replicate V.length b ++ rs) cs := by
  rw [replace_group V b v U rs cs]
  simpa only [List.nil_append,List.append_assoc] using
    replace_group U a u [] (List.replicate V.length b ++ rs) cs

private theorem overlap_erase (B : Matrix n) (a b : Fin n) :
    overlapNum B b a = expand B (a :: (List.finRange n).erase b) (List.finRange n) := by
  simp only [overlapNum,Laplace.sum,first_erase,expand]

theorem two_point_center (nd : (U++V).Nodup) (lu : U.length = ℓ) (lv : V.length = ℓ)
    (ha : a ∈ U) (hb : b ∈ V) (u : ∀ i ∈ U, B i = B a) (v : ∀ i ∈ V, B i = B b) :
    let cs := List.finRange n
    let rs := cs.filter (fun i => !(U++V).contains i)
    rs.length + 2*ℓ = cs.length ∧
    per B = expand B (List.replicate ℓ a ++ List.replicate ℓ b ++ rs) cs ∧
    overlapNum B b a = expand B (List.replicate (ℓ+1) a ++ List.replicate (ℓ-1) b ++ rs) cs ∧
    overlapNum B a b = expand B (List.replicate (ℓ-1) a ++ List.replicate (ℓ+1) b ++ rs) cs := by
  intro cs rs
  have p : cs.Perm (U++V++rs) := rest_perm _ nd
  have hc : cs.Nodup := range_nd n
  refine ⟨?_,?_,?_,?_⟩
  · have h := p.length_eq
    rw [List.length_append,List.length_append] at h
    omega
  · rw [per,expand_perm B p cs hc,both U V a b u v,lu,lv]
  · have no : b ∉ U := fun h => (List.pairwise_append.mp nd).2.2 b h b hb rfl
    have q := p.erase b
    rw [List.erase_append_left rs (List.mem_append.mpr (.inr hb)),List.erase_append_right V no] at q
    rw [overlap_erase,expand_perm B (q.cons a) cs hc]
    have g := both (a::U) (V.erase b) a b
      (fun i hi => u i (by rcases List.mem_cons.mp hi with h|h; exact h ▸ ha; exact h))
      (fun i hi => v i (List.mem_of_mem_erase hi)) rs cs
    rw [List.length_cons,List.length_erase_of_mem hb,lu,lv] at g
    exact g
  · have q := p.erase a
    rw [List.erase_append_left rs (List.mem_append.mpr (.inl ha)),List.erase_append_left V ha] at q
    have perm : (b :: (U.erase a ++ V ++ rs)).Perm (U.erase a ++ (b::V) ++ rs) := by
      apply List.perm_iff_count.mpr
      intro i
      simp only [List.count_cons,List.count_append]
      omega
    rw [overlap_erase,expand_perm B ((q.cons b).trans perm) cs hc]
    have g := both (U.erase a) (b::V) a b
      (fun i hi => u i (List.mem_of_mem_erase hi))
      (fun i hi => v i (by rcases List.mem_cons.mp hi with h|h; exact h ▸ hb; exact h)) rs cs
    rw [List.length_cons,List.length_erase_of_mem ha,lu,lv] at g
    exact g
end Minc
