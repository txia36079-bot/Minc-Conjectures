import RawEnergy
import LocalBands

namespace Minc.Raw
open Average Kernel
variable {n k q : Nat} {A : Matrix n} {u s i : Fin n} {e : Int}

private theorem mass_sum (xs : List (Fin n)) (f : Fin n → Int) (w : Fin n → Nat)
    (B : Int) (h : ∀ t, 0 < w t → 0 ≤ f t ∧ f t ≤ B) :
    0 ≤ total xs (fun t => (w t : Int)*f t) ∧
    total xs (fun t => (w t : Int)*f t) ≤ ((xs.map w).sum : Int)*B := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have one : 0 ≤ (w a : Int)*f a ∧ (w a : Int)*f a ≤ (w a : Int)*B := by
      by_cases he : w a = 0
      · simp [he]
      obtain ⟨lo,hi⟩ := h a (Nat.pos_of_ne_zero he)
      exact ⟨Int.mul_nonneg (Int.ofNat_nonneg _) lo,
        Int.mul_le_mul_of_nonneg_left hi (Int.ofNat_nonneg _)⟩
    simp only [total,List.map_cons,List.sum_cons,Int.natCast_add,Int.add_mul] at *
    exact ⟨Int.add_nonneg one.1 ih.1, Int.add_le_add one.2 ih.2⟩

/-- Pair the Gram column with the reference row, counting each supporting
row according to its multiplicity in the column. -/
theorem column_mass (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (close : ColumnClose A e u s i) :
    0 ≤ H A u s (row A s) (col A i) ∧
    H A u s (row A s) (col A i) ≤ 2*(k:Int)*per A := by
  obtain ⟨pair, bands⟩ := local_bands hus hm hk budget nn width floor supp close
  have point (t : Fin n) (ht : 0 < A t i) :
      0 ≤ H A u s (row A s) (row A t) ∧
      H A u s (row A s) (row A t) ≤ 2*(per A:Int) := by
    by_cases hu : t = u
    · subst t
      rw [background_su A u s hus]
      omega
    by_cases hs : t = s
    · subst t
      rw [background_ss A u s hus]
      unfold InBand at pair
      omega
    have h := bands t (rest_mem hu hs) ht
    have edge := h.b
    rw [h.overlap_H]
    unfold InBand at edge
    omega
  have eq : H A u s (row A s) (col A i) =
      total (List.finRange n) (fun t => (A t i:Int)*H A u s (row A s) (row A t)) :=
    Schur.K_sum_right (background A u s) (List.finRange n) (fun t => (A t i:Int))
      (row A) (row A s)
  have total_bound := mass_sum (List.finRange n) (fun t => H A u s (row A s) (row A t))
    (fun t => A t i) (2*(per A:Int)) point
  rw [hm.1.2 i, Int.mul_left_comm (k:Int) 2, ← Int.mul_assoc 2] at total_bound
  rw [eq]
  exact total_bound

end Minc.Raw
