import LocalBands
import CellMass
import TiltReduce
import ZeroCell

namespace Minc
open Kernel
variable {n k q : Nat} {A : Matrix n} {e : Int} {u s i : Fin n}

theorem local_tilt (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (close : ColumnClose A e u s i) :
    let P := (per A:Int)
    let c := (minor A [u] [i]:Int)
    let m := 1000*e
    (-(21000000*m*m*c) ≤ P*tiltNum A u s i ∧ P*tiltNum A u s i ≤ 21000000*m*m*c) := by
  intro P c m
  have small : 500000000000*e ≤ (per A:Int) := by omega
  obtain ⟨h,bands⟩ := local_bands hus hm hk budget nn width floor supp close
  have band := h
  unfold InBand at band
  obtain ⟨t,ht,ut,_⟩ := close
  have cell := zero_cell hm hk budget nn small floor supp ut ht
  have gap := support_gap hm hk hn budget nn small floor supp u s i
  have w : e ≤ 1000*e := by omega
  have wide := Int.le_trans floor (Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul w w nn (by omega)) (Int.ofNat_nonneg (k)))
  have err := row_point hus i bands hm hk budget (by omega) (by omega) (by omega) gap wide h
  let cs := (minor A [s] [i]:Int)
  have hp : 0 < P := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have hc : 0 < c := Int.ofNat_pos.mpr (hm.minor_pos (by omega) hk u i)
  apply tilt_reduce P m c _ (c*A u i-cs*A s i) (c*A u i+cs*A s i)
    hp hc (by unfold m; omega) (by unfold m P; omega) _ _ err
  · have a := cell_mass hm hk hn budget nn small floor supp u i
    have b := cell_mass hm hk hn budget nn small floor supp s i
    have sq := Int.mul_nonneg (show 0 ≤ 1000*e by omega) (show 0 ≤ 1000*e by omega)
    rw [Int.mul_add,Int.mul_assoc 20000000]
    rw [Int.mul_assoc 8] at a b
    unfold P c cs m
    omega
  · have l := Int.mul_nonneg (Int.le_of_lt hc) (Int.ofNat_nonneg (A u i))
    have r : 0 ≤ cs*A s i := Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
    omega
end Minc
