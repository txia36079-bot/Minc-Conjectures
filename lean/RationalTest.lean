import FourTest
namespace Minc.Kernel
open Cubic Stable

private theorem bound_scale {D B X : Int} (hD : 0 < D) (h : bounded B X) :
    bounded (D*B) (D*X) := by
  have lo := Int.mul_le_mul_of_nonneg_left h.1 (Int.le_of_lt hD)
  rw [Int.mul_neg] at lo
  exact ⟨lo, Int.mul_le_mul_of_nonneg_left h.2 (Int.le_of_lt hD)⟩

variable {n : Nat} (A : Matrix n) (u s t v i : Fin n)

/-- Clear the denominator D in the cubic test by scaling the reference row. -/
theorem four_test_scaled (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t)
    (ht : 0 < gNum A u s t i) (hv : 0 < gNum A u s v i)
    (close : 16 * schur A u s t i (row A v) (row A v) ≤ gNum A u s v i * gNum A u s v i)
    (D : Int) (hD : 0 < D)
    (w : Fin n → Int) (hw : four A u s t v i (row A v) (row A t) w = 0)
    (small : schur A u s t i w w ≤
      4 * (D*D) * (gNum A u s t i * gNum A u s t i) * (gNum A u s v i * gNum A u s v i)) :
    let L := four A u s t v i
    let a := fun j => D * normRow A u s t v i j
    0 < L a a a ∧ bounded (L a a a) (L a a w) ∧ bounded (8 * L a a a) (L a w w) := by
  have ps := schur_nonneg A u s t i hus htu hts
  have small' : schur A u s t i w w ≤
      4 * ((D*gNum A u s t i)*(D*gNum A u s t i)) * (gNum A u s v i * gNum A u s v i) :=
    by simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using small
  have b := four_test_scalar _ _ _ (schur A u s t i (row A v) w) _
    (Int.mul_pos hD ht) hv close (ps w) small'
    (Schur.cauchy (form A u s t i) (row A t) ps (row A v) w)
  have c := And.intro (Int.mul_pos hD b.1)
    (And.intro (bound_scale hD b.2.1) (bound_scale hD b.2.2))
  have e := four_aaa A u s t v i htu hts hvu hvs hvt
  have f := four_aaw A u s t v i hvu hvs hvt w hw
  have g := four_aww A u s t v i hvu hvs hvt w hw
  unfold four at e f g ⊢
  have hc := (range_nd n).erase i
  simp only [tri_scale, tri_scale₂ _ _ _ _ _ _ _ hc, tri_scale₃ _ _ _ _ _ _ _ hc, e, f, g]
  simpa only [Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using c

end Minc.Kernel
