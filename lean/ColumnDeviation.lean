import ColumnMass

namespace Minc.Raw
open Average Kernel
variable {n k q : Nat} {A : Matrix n} {u s i : Fin n} {e : Int}

private theorem weighted_interval (xs : List (Fin n)) (f : Fin n → Int) (w : Fin n → Nat)
    (L U : Int) (h : ∀ t, 0 < w t → L ≤ f t ∧ f t ≤ U) :
    ((xs.map w).sum : Int)*L ≤ total xs (fun t => (w t : Int)*f t) ∧
    total xs (fun t => (w t : Int)*f t) ≤ ((xs.map w).sum : Int)*U := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have one : (w a : Int)*L ≤ (w a : Int)*f a ∧ (w a : Int)*f a ≤ (w a : Int)*U := by
      by_cases he : w a = 0
      · simp [he]
      obtain ⟨lo,hi⟩ := h a (Nat.pos_of_ne_zero he)
      exact ⟨Int.mul_le_mul_of_nonneg_left lo (Int.ofNat_nonneg _),
        Int.mul_le_mul_of_nonneg_left hi (Int.ofNat_nonneg _)⟩
    simp only [total,List.map_cons,List.sum_cons,Int.natCast_add,Int.add_mul] at *
    exact ⟨Int.add_le_add one.1 ih.1, Int.add_le_add one.2 ih.2⟩

/-- The overlap with the Gram column differs from kP by at most the
band width times the column mass. -/
theorem column_deviation (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (close : ColumnClose A e u s i) :
    -((k:Int)*(1000*e)) ≤ H A u s (row A s) (col A i) - (k:Int)*per A ∧
    H A u s (row A s) (col A i) - (k:Int)*per A ≤ (k:Int)*(1000*e) := by
  obtain ⟨pair, bands⟩ := local_bands hus hm hk budget nn width floor supp close
  have point (t : Fin n) (ht : 0 < A t i) :
      (per A:Int)-1000*e ≤ H A u s (row A s) (row A t) ∧
      H A u s (row A s) (row A t) ≤ (per A:Int)+1000*e := by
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
  have dev := weighted_interval (List.finRange n) (fun t => H A u s (row A s) (row A t))
    (fun t => A t i) _ _ point
  rw [hm.1.2 i, Int.mul_sub, Int.mul_add, ← eq] at dev
  omega

end Minc.Raw
