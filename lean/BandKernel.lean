import BandBackground
import BandScalar
import FourNorm
import SchurTriangle

namespace Minc.BandTriple
open Kernel
variable {n k q : Nat} {A : Matrix n} {u s t v : Fin n} {m : Int}

private theorem shifted (B : Schur.Form (Fin n)) (a x y : Fin n → Int)
    (g h W : Int) (hd : 0 < B.K a a) (ps : ∀ w, 0 ≤ Schur.M B a w w)
    (tr : let z := Schur.diff g h y x
          B.K x x * W ≤ -(3 * B.K z z)) :
    B.K a a * B.K x x * W ≤ 6*(g*g*Schur.M B a y y + h*h*Schur.M B a x x) := by
  let z := Schur.diff g h y x
  have e := Schur.triangle B a ps g h y x
  have sq : 0 ≤ B.K a z * B.K a z := by
    by_cases l : 0 ≤ B.K a z
    · exact Int.mul_nonneg l l
    have p : 0 ≤ -B.K a z := by omega
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg p p
  have q := Int.mul_le_mul_of_nonneg_left tr (Int.le_of_lt hd)
  change B.K a a * (B.K x x * W) ≤ B.K a a * (-(3 * B.K z z)) at q
  rw [Int.mul_neg, Int.mul_left_comm _ 3] at q
  rw [Int.mul_assoc]
  change B.K a z * B.K a z - B.K a a * B.K z z ≤ _ at e
  omega

theorem kernel_error (ht : BandTriple A k m u s t) (hv : BandTriple A k m u s v)
    (hvt : v ≠ t) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (width : 80*m ≤ (per A : Int)) (i : Fin n) :
    (per A : Int)*per A*schur A u s t i (row A v) (row A v) ≤
      48000*m*m*gNum A u s v i*gNum A u s v i := by
  have pos (r : Fin n) : 0 < (overlapNum A u r : Int) :=
    Int.ofNat_pos.mpr (Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower (by omega) hk u r))
  have hd : 0 < H A u s (row A s) (row A s) := by rw [ht.background_diag]; exact pos s
  have tr := ht.transfer hm hk budget i (row A v)
  rw [four_cross_g A u s t v i ht.ut.symm ht.st.symm hv.ut.symm hv.st.symm hvt] at tr
  have ps := ht.background_psd hm hk budget
  have hw := shifted (background A u s) (row A s) (row A t) (row A v)
    (gNum A u s t i) (gNum A u s v i) _ hd ps tr
  exact band_scalar _ _ _ _ _ _ _ _ _ _ _ (Int.ofNat_pos.mpr (per_pos A hm.1 (by omega)))
    hd (ht.background_pos hm hk budget) (by rw [ht.overlap_H]; exact pos t)
    (by rw [hv.overlap_H]; exact pos v) (ht.g_pos hm hk budget i) (hv.g_pos hm hk budget i)
    ht.nonneg (ps _) (ps _) (schur_nonneg A u s t i ht.us ht.ut.symm ht.st.symm _)
    (ht.ratio hv hm hk budget width i)
    (by simpa only [Int.mul_assoc] using ht.background_error hm hk budget)
    (by simpa only [Int.mul_assoc] using hv.background_error hm hk budget)
    (ht.background_lower hm hk budget width) hw
end Minc.BandTriple
