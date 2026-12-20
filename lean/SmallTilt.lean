import PointBound
import ZeroCell
import LocalBands

namespace Minc
open Kernel
variable {n k q : Nat} {A : Matrix n} {u s i : Fin n} {e : Int}

private theorem absorb_row (P m c a b g T : Int) (width : 21*m ≤ P)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (err : -(21*m*c*(a+b+g)) ≤ P*(T-c*(a-b))) :
    -(2*c*b*P + 21*m*c*g) ≤ P*T := by
  have le := Int.mul_le_mul_of_nonneg_right width (Int.mul_nonneg hc (Int.add_nonneg ha hb))
  rw [← Int.mul_assoc, ← Int.mul_assoc P] at le
  rw [Int.mul_add (21*m*c)] at err
  rw [Int.mul_sub, ← Int.mul_assoc P c, Int.mul_sub] at err
  rw [Int.mul_add (P*c)] at le
  rw [show 2*c*b*P = 2*(P*c*b) by ac_rfl]
  omega

theorem small_tilt (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (close : ColumnClose A e u s i) (g : Int) (hg : 0 ≤ g) (gg : gapNum A u s ≤ g*g) :
    -(2*(minor A [u] [i]:Int)*minor A [s] [i]*A s i*per A +
      21*(1000*e)*minor A [u] [i]*g) ≤ (per A:Int)*tiltNum A u s i := by
  let c := (minor A [u] [i]:Int)
  let cs := (minor A [s] [i]:Int)
  let Y := c*A u i - cs*A s i
  let y := c*A u i + cs*A s i
  have small : 500000000000*e ≤ (per A:Int) := by omega
  obtain ⟨band,bands⟩ := local_bands hus hm hk budget nn width floor supp close
  unfold InBand at band
  obtain ⟨t,ht,ut,_⟩ := close
  have cell := zero_cell hm hk budget nn small floor supp ut ht
  have gap := support_gap hm hk hn budget nn small floor supp u s i
  obtain ⟨D,hd,b,hb,hw,mass,l,r⟩ := row_estimate hus i bands hm hk budget (by omega) gap
  have left : 0 ≤ c*A u i := Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  have right : 0 ≤ cs*A s i := Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  have yy : -y ≤ Y ∧ Y ≤ y := by unfold Y y; omega
  have err := point_bound i bands hm hk budget (by omega) (by omega) (by omega) D hd b hb
    (tiltNum A u s i) Y (gapNum A u s) g y
    (Schur.M (background A u s) (row A s) (meanNumerator A u s i b) (row A u))
    (gap_nonneg A u s hus) hg gg (Int.add_nonneg left right) yy hw mass l r
  rw [Int.mul_assoc (2*c) cs (A s i)]
  exact absorb_row (per A) (1000*e) c _ _ g _ (by omega) (Int.ofNat_nonneg _) left right err.1

end Minc
