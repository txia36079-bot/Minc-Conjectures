import PackedRadius

namespace Minc

/-- Select exactly ℓ distinct rows from the disjoint bands in their
original list order. The empty selection is allowed. -/
theorem band_rows {ι : Type} (xs : List ι) (hx : xs.Nodup) (f : ι → Int)
    (L : Int) (hL : 0 < L) (N m k ℓ : Nat) (size : 2*m*ℓ ≤ k*N) (hm : 0 < m)
    (h : ∀ j : Nat, j < N → k ≤ 2*m*
      (xs.filter fun i => decide (3*L*j ≤ f i ∧ f i ≤ 3*L*j+2*L)).length) :
    ∃ ys : List ι, ys.Sublist xs ∧ ys.Nodup ∧ ys.length = ℓ ∧
      ∀ i ∈ ys, 0 ≤ f i ∧ f i ≤ 3*L*N := by
  let pool := xs.filter fun i => decide (0 ≤ f i ∧ f i < 3*L*N)
  have enough : ℓ ≤ pool.length := Nat.le_of_mul_le_mul_left
    (Nat.le_trans size (band_packing_product xs f L hL N m k h)) (by omega)
  have sub : (pool.take ℓ).Sublist pool := List.take_sublist _ _
  have orig : (pool.take ℓ).Sublist xs := sub.trans List.filter_sublist
  refine ⟨pool.take ℓ,orig,hx.sublist orig,?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left enough]
  · intro i hi
    have v := of_decide_eq_true (List.mem_filter.mp (sub.subset hi)).2
    exact ⟨v.1,Int.le_of_lt v.2⟩

end Minc
