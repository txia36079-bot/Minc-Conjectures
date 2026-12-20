import Cut

namespace Minc.Cut
variable {ι : Type}

def pairs (S T : List ι) (w : ι → Nat) :=
  total S fun v => total T fun u => w v * w u

private theorem pull_left (l : List ι) (w : ι → Nat) (a : Nat) :
    total l (fun i => a * w i) = a * total l w := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    rw [ih]

theorem pairs_eq (S T : List ι) (w : ι → Nat) :
    pairs S T w = total S w * total T w := by
  unfold pairs
  simp only [pull_left]
  simp only [Nat.mul_comm _ (total T w), pull_left]

private theorem band_totals (l : List ι) (w : ι → Nat) (m : Nat) (b : ι → Bool)
    (cap : ∀ i, w i ≤ m) :
    total (l.filter b) w ≤ total l w ∧ total (l.filter b) w ≤ m*(l.filter b).length := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    have := cap i
    cases h : b i <;>
      simp only [total,List.filter_cons,h,if_true,if_false,Bool.false_eq_true,
        List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢ <;> omega

/-- Splitting k between the two sides lets each term use the bound
for a different filtered factor. This removes a factor of two. -/
theorem band_count_sharp (S T : List ι) (w : ι → Nat) (k m : Nat) (b : ι → Bool)
    (mass : total S w + total T w = k) (cap : ∀ i, w i ≤ m) :
    k*pairs (S.filter b) (T.filter b) w ≤
      m*((S.filter b).length+(T.filter b).length)*pairs S T w := by
  obtain ⟨hs,ls⟩ := band_totals S w m b cap
  obtain ⟨ht,lt⟩ := band_totals T w m b cap
  rw [pairs_eq,pairs_eq,← mass,Nat.add_mul,Nat.mul_add m,Nat.add_mul]
  apply Nat.add_le_add
  · apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ls ht))
    exact Nat.le_of_eq (by ac_rfl)
  · apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hs lt))
    exact Nat.le_of_eq (by ac_rfl)

/-- The manuscript's larger-side argument for one column of the cut. -/
theorem band_count (S T : List ι) (w : ι → Nat) (k m : Nat) (b : ι → Bool)
    (mass : total S w + total T w = k) (cap : ∀ i, w i ≤ m) :
    k*pairs (S.filter b) (T.filter b) w ≤
      2*m*((S.filter b).length+(T.filter b).length)*pairs S T w := by
  obtain ⟨hs,ls⟩ := band_totals S w m b cap
  obtain ⟨ht,lt⟩ := band_totals T w m b cap
  rw [pairs_eq,pairs_eq]
  rcases Nat.le_total (total T w) (total S w) with a | a
  · have bound := Nat.le_trans ls (Nat.mul_le_mul_left m (Nat.le_add_right _ (T.filter b).length))
    apply Nat.le_trans (Nat.mul_le_mul (show k ≤ 2*total S w by omega) (Nat.mul_le_mul bound ht))
    exact Nat.le_of_eq (by ac_rfl)
  · have bound := Nat.le_trans lt (Nat.mul_le_mul_left m (Nat.le_add_left _ (S.filter b).length))
    apply Nat.le_trans (Nat.mul_le_mul (show k ≤ 2*total T w by omega) (Nat.mul_le_mul hs bound))
    exact Nat.le_of_eq (by ac_rfl)

end Minc.Cut
