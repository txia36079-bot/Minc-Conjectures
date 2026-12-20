import Model

namespace Minc
variable {n : Nat}

/-- Local minimality among all redistributions within the specified row budget. -/
def LocalMinimum (A : Matrix n) (k q : Nat) : Prop :=
  Regular A k ∧ ∀ B : Matrix n, Regular B k → q * changed A B ≤ k → per A ≤ per B

theorem localMinimum_iff_no_drop (A : Matrix n) (k q : Nat) (ha : Regular A k) :
    LocalMinimum A k q ↔
      ¬ ∃ B : Matrix n, Regular B k ∧ per B < per A ∧ q * changed A B ≤ k := by
  constructor
  · rintro hm ⟨B,hb,drop,size⟩
    exact Nat.not_lt_of_ge (hm.2 B hb size) drop
  · intro h
    refine ⟨ha, ?_⟩
    intro B hb size
    exact Nat.le_of_not_lt (fun drop => h ⟨B,hb,drop,size⟩)

/-- The missing estimates must hold for local minima, with threshold depending on q. -/
def LocalRigidityBounds : Prop :=
  ∀ q : Nat, 0 < q → ∃ K : Nat, 0 < K ∧ ∀ k n : Nat, K ≤ k → k ≤ n →
    ∀ A : Matrix n, LocalMinimum A k q → ∀ u i, 2 ≤ A u i →
      ∃ (s a : Fin n) (e₁ e₂ : Nat),
        A s i = 0 ∧ A u a < A s a ∧ e₁ + e₂ < per A ∧
        ((A u i : Int) - A u a + A s a) * per A ≤ deltaNum A k u s i a + e₁ ∧
        deltaNum A k u s i a ≤ 2 * (per A : Int) + e₂

theorem sparse_of_local_rigidity (h : LocalRigidityBounds) : SparseDescent := by
  intro q hq
  obtain ⟨K,hK,step⟩ := h q hq
  refine ⟨K,hK,?_⟩
  intro k n hk hn A ha nonsimple
  apply Classical.byContradiction
  intro noDrop
  have hm := (localMinimum_iff_no_drop A k q ha).mpr noDrop
  apply nonsimple
  intro u i
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨s,a,e,f,_,ha',he,hl,hu⟩ := step k n hk hn A hm u i bad
  have m : (3 : Int) ≤ (A u i : Int) - A u a + A s a := by omega
  have b := Int.mul_le_mul_of_nonneg_right m (Int.ofNat_nonneg (per A))
  omega

theorem rigidity_of_local (h : LocalRigidityBounds) : RigidityBounds := by
  obtain ⟨K,hK,step⟩ := h 1 (by decide)
  refine ⟨K,hK,?_⟩
  intro k n hk hn A hm
  exact step k n hk hn A ⟨hm.1,fun B hb _ => hm.2 B hb⟩

end Minc
