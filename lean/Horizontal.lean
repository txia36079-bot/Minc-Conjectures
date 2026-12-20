import BandSize

namespace Minc
variable {n k q m : Nat} {A : Matrix n}

theorem horizontal (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (cap : ∀ v j, A v j ≤ m) (f : Fin n → Int) (L : Nat) (hL : 0 < L)
    (t : Int) (high : ∃ v ∈ List.finRange n, t ≤ f v)
    (low : ∃ w ∈ List.finRange n, f w < t)
    (edge : ∀ v w j, v ≠ w → t ≤ f v → f w < t → 0 < A v j → 0 < A w j →
      -((per A:Int)*L) ≤ (per A:Int)*(((k:Int)*minor A [v] [j]-(k:Int)*minor A [w] [j])-(f v-f w))) :
    k ≤ 2*m*((List.finRange n).filter fun i =>
      decide (t-2*(L:Int) ≤ f i ∧ f i ≤ t+2*(L:Int))).length := by
  let p := fun i => decide (t ≤ f i)
  let b := fun i => decide (t-2*(L:Int) ≤ f i ∧ f i ≤ t+2*(L:Int))
  obtain ⟨x,hx,h⟩ := high
  obtain ⟨y,hy,g⟩ := low
  have hs : (List.finRange n).filter p ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx,by simp [p,h]⟩)
  have ht : (List.finRange n).filter (fun i => !p i) ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.mpr ⟨hy,by simp [p,g]⟩)
  apply band_size hm hk budget cap p b L hL hs ht
  intro v hv w hw j pv pw
  have a : t ≤ f v := by simpa [p] using (List.mem_filter.mp hv).2
  have d : f w < t := by simpa [p] using (List.mem_filter.mp hw).2
  have ne : v ≠ w := by intro eq; subst w; omega
  have e := edge v w j ne a d pv pw
  rw [← Int.mul_neg] at e
  have hp := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have l := Int.le_of_mul_le_mul_left e hp
  simp only [← Int.natCast_mul] at l
  split
  · omega
  · rename_i out
    simp [b] at out
    omega
end Minc
