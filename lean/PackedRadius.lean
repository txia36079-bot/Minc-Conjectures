import BandPacking

namespace Minc
variable {ι : Type} (xs : List ι) (f : ι → Int) (L : Int) (m k : Nat)

private theorem filter_le (p q : ι → Bool) (h : ∀ i, p i = true → q i = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x
    cases a : p x <;> cases b : q x <;> simp [a,b] at * <;> omega

private theorem one_side (hL : 0 < L) (hm : 0 < m) (hk : 0 < k)
    (cut : ∀ p : Int, 0 < p → p ≤ 12*L*m →
      k ≤ 2*m*(xs.filter fun i => decide (p-2*L ≤ f i ∧ f i ≤ p+2*L)).length) :
    k ≤ (xs.filter fun i => decide (0 ≤ f i ∧ f i ≤ 12*L*m)).length := by
  have rad : 3*(2*L)*((2*m:Nat):Int) = 12*L*m := by
    rw [Int.natCast_mul, show ((2:Nat):Int) = 2 by decide,
      show (12:Int) = 3*2*2 by decide]
    ac_rfl
  rw [← rad]
  apply band_packing xs f (2*L) (by omega) (2*m) m k (by omega) (by omega) hk
  intro j hj
  let a := 3*(2*L)*(j:Int)
  have pos : 0 ≤ a := Int.mul_nonneg (by omega) (Int.ofNat_nonneg _)
  have hi : a+3*(2*L) ≤ 12*L*m := by
    rw [← rad]
    have v := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hj) (by omega : 0 ≤ 3*(2*L))
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one] at v
    exact v
  refine Nat.le_trans (cut (a+2*L) (by omega) (by omega)) (Nat.mul_le_mul_left _ ?_)
  apply filter_le
  intro i
  simp only [decide_eq_true_eq]
  unfold a
  omega

/-- If the range leaves the central interval, the zero point and an
outside point witness every cut on the corresponding half interval. -/
theorem packed_radius (hL : 0 < L) (hm : 0 < m) (hk : 0 < k)
    (size : k ≤ xs.length) (zero : ∃ i ∈ xs, f i = 0)
    (cut : ∀ p : Int, -(12*L*m) ≤ p → p ≤ 12*L*m →
      (∃ i ∈ xs, f i ≥ p) → (∃ i ∈ xs, f i < p) →
      k ≤ 2*m*(xs.filter fun i => decide (p-2*L ≤ f i ∧ f i ≤ p+2*L)).length) :
    k ≤ (xs.filter fun i => decide (-(12*L*m) ≤ f i ∧ f i ≤ 12*L*m)).length := by
  obtain ⟨z,hz,ez⟩ := zero
  have nn : 0 ≤ 12*L*m := Int.mul_nonneg (by omega) (Int.ofNat_nonneg _)
  by_cases above : ∃ i ∈ xs, 12*L*m < f i
  · obtain ⟨a,ha,ea⟩ := above
    have h := one_side xs f L m k hL hm hk (fun p hp le =>
      cut p (by omega) le ⟨a,ha,by omega⟩ ⟨z,hz,by omega⟩)
    refine Nat.le_trans h (filter_le xs _ _ ?_)
    intro i
    simp only [decide_eq_true_eq]
    omega
  by_cases below : ∃ i ∈ xs, f i < -(12*L*m)
  · obtain ⟨a,ha,ea⟩ := below
    have h := one_side xs (fun i => -f i) L m k hL hm hk (by
      intro p hp le
      have h := cut (-p) (by omega) (by omega) ⟨z,hz,by omega⟩ ⟨a,ha,by omega⟩
      refine Nat.le_trans h (Nat.mul_le_mul_left _ (filter_le xs _ _ ?_))
      intro i
      simp only [decide_eq_true_eq]
      omega)
    refine Nat.le_trans h (filter_le xs _ _ ?_)
    intro i
    simp only [decide_eq_true_eq]
    omega
  have all (i) (hi : i ∈ xs) : -(12*L*m) ≤ f i ∧ f i ≤ 12*L*m :=
    ⟨Int.le_of_not_gt fun h => below ⟨i,hi,h⟩, Int.le_of_not_gt fun h => above ⟨i,hi,h⟩⟩
  rw [List.filter_eq_self.mpr (fun i hi => decide_eq_true (all i hi))]
  exact size

end Minc
