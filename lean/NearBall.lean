import Close

namespace Minc
variable {n k q d : Nat} {A : Matrix n}

theorem nodup_length_le {α : Type} [DecidableEq α] (xs ys : List α)
    (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    have h : a ∈ ys := sub (by simp)
    have incl : xs ⊆ ys.erase a := by
      intro x hx
      have ne : x ≠ a := by intro eq; subst x; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hx))
    have l := ih _ nd' incl
    rw [List.length_erase_of_mem h] at l
    have := List.length_pos_of_mem h
    rw [List.length_cons]
    omega

private theorem near_trans (d a b x y z : Nat)
    (h : d*x ≤ d*y + a*x) (g : d*y ≤ d*z + b*y) :
    d*x ≤ d*z + (a+b)*x := by
  rw [Nat.add_mul]
  by_cases le : y ≤ x
  · have := Nat.mul_le_mul_left b le
    omega
  have t := Nat.mul_le_mul_left (d-b) (Nat.le_of_not_ge le)
  rw [Nat.sub_mul,Nat.sub_mul] at t
  omega

/-- Grow a list one crossing at a time. Each new vertex is attached to
a previous one by a pair of two-step arcs. -/
theorem LocalMinimum.near_ball (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 2 ≤ k) (hd : 2*d*d ≤ k) (u : Fin n) (ℓ : Nat) (hl : ℓ ≤ n) :
    ∃ rows : List (Fin n), rows.Nodup ∧ rows.length = ℓ ∧
      ∀ v ∈ rows, ∀ i,
        d*minor A [v] [i] ≤ d*minor A [u] [i] + 2*ℓ*minor A [v] [i] ∧
        d*minor A [u] [i] ≤ d*minor A [v] [i] + 2*ℓ*minor A [u] [i] := by
  induction ℓ with
  | zero => exact ⟨[],by simp⟩
  | succ ℓ ih =>
    by_cases empty : ℓ = 0
    · subst ℓ
      refine ⟨[u], by simp, rfl, ?_⟩
      intro v hv i
      have : v = u := by simpa using hv
      subst v
      omega
    obtain ⟨rows,nd,len,good⟩ := ih (by omega)
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (show 0 < rows.length by omega)
    have outside : ∃ y : Fin n, y ∉ rows := by
      apply Classical.byContradiction
      intro h
      have sub : List.finRange n ⊆ rows :=
        fun y _ => Classical.byContradiction (fun hy => h ⟨y,hy⟩)
      have l := nodup_length_le _ _ (range_nd n) sub
      rw [List.length_finRange] at l
      omega
    obtain ⟨y,hy⟩ := outside
    obtain ⟨v,s,hv,hs,vs,sv⟩ := hm.close_cross hq hk hd (fun i => decide (i ∈ rows))
      ⟨x,by simp [hx]⟩ ⟨y,by simp [hy]⟩
    have vin := of_decide_eq_true hv
    have sout := of_decide_eq_false hs
    refine ⟨s::rows,List.nodup_cons.mpr ⟨sout,nd⟩,by simp [len],?_⟩
    intro t ht i
    rcases List.mem_cons.mp ht with eq | mem
    · subst t
      have f := near_trans _ _ _ _ _ _ (sv i) (good v vin i).1
      have b := near_trans _ _ _ _ _ _ (good v vin i).2 (vs i)
      rw [show 2 + 2*ℓ = 2*ℓ.succ by omega] at f
      rw [show 2*ℓ + 2 = 2*ℓ.succ by omega] at b
      exact ⟨f,b⟩
    · have g := good t mem i
      rw [Nat.mul_succ 2, Nat.add_mul, Nat.add_mul  _ _ (minor A [u] [i])]
      omega

end Minc
