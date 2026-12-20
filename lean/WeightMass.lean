import BandAverage

namespace Minc
open Average Kernel
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

private theorem mass_lower (l : List (Fin n)) (f : Fin n → Nat) (b : Fin n → Int)
    (hb : ∀ t ∈ l, 0 < b t) :
    ((l.map f).sum : Int) ≤ total l (fun t => (f t : Int)*b t) := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,Int.natCast_add]
    apply Int.add_le_add _ (ih (fun t ht => hb t (List.mem_cons_of_mem a ht)))
    have p : 1 ≤ b a := hb a (by simp)
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left p (Int.ofNat_nonneg (f a))

/-- Dropping the two named rows loses at most their combined mass. -/
theorem weight_mass_pos (ha : Regular A k) (i : Fin n) (b : Fin n → Int)
    (hb : ∀ t ∈ rest u s, 0 < b t) (gap : A u i + A s i < k) :
    0 < total (rest u s) (fun t => (A t i : Int)*b t) := by
  apply Int.lt_of_lt_of_le _ (mass_lower (rest u s) (fun t => A t i) b hb)
  apply Int.ofNat_pos.mpr
  have h := ha.2 i
  rw [Column.take_out _ u (Laplace.member u)] at h
  unfold rest
  rw [← double_erase]
  by_cases hs : s ∈ (List.finRange n).erase u
  · rw [Column.take_out _ s hs] at h
    omega
  rw [List.erase_of_not_mem hs]
  omega

theorem weight_mass (_bands : ∀ t ∈ rest u s, BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (_hk : 2 ≤ k) (_budget : q*3 ≤ k)
    (i : Fin n) (D : Int) (_hD : 0 < D) (b : Fin n → Int)
    (hb : ∀ t ∈ rest u s, 0 < b t ∧ b t*gNum A u s t i = D)
    (gap : A u i + A s i < k) :
    0 < total (rest u s) (fun t => (A t i : Int)*b t) :=
  weight_mass_pos hm.1 i b (fun t ht => (hb t ht).1) gap

end Minc
