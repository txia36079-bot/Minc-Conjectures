import LocalBands
import ZeroCell
import UnitPoint
import UnitReduce

namespace Minc
open Kernel
variable {n k q : Nat} {A : Matrix n} {e : Int} {u s i : Fin n}

private theorem entry_cap (P k e a c d : Int) (hp : 0 < P) (hk : 0 ≤ k) (nn : 0 ≤ e)
    (hc : 0 ≤ c) (width : 8000*e ≤ P)
    (entry : P*P*a ≤ 400*k*(100*e)*(100*e)) (cap : k*c ≤ 2*d) :
    P*c*a ≤ 1000*e*d := by
  have pa : P*a ≤ 500*e*k := by
    apply Int.le_of_mul_le_mul_left _ hp
    calc
      _ = P*P*a := by ac_rfl
      _ ≤ 400*k*(100*e)*(100*e) := entry
      _ = 8000*e*(500*e*k) := by
        rw [show 400*k*(100*e)*(100*e) = (400*100*100)*(k*e*e) by ac_rfl,
          show (400*100*100 : Int) = 8000*500 by decide]
        ac_rfl
      _ ≤ P*(500*e*k) := Int.mul_le_mul_of_nonneg_right width
        (Int.mul_nonneg (Int.mul_nonneg (by decide) nn) hk)
  calc
    P*c*a = P*a*c := by ac_rfl
    _ ≤ 500*e*k*c := Int.mul_le_mul_of_nonneg_right pa hc
    _ = 500*e*(k*c) := by ac_rfl
    _ ≤ 500*e*(2*d) := Int.mul_le_mul_of_nonneg_left cap (Int.mul_nonneg (by decide) nn)
    _ = 1000*e*d := by rw [show (1000:Int) = 500*2 by decide]; ac_rfl

/-- Local second-minor comparison for two rows linked to a given column. -/
theorem local_unit (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (close : ColumnClose A e u s i) (j : Fin n) (hji : j ≠ i) :
    let P := (per A : Int)
    let m := 1000*e
    let c := (minor A [u] [i] : Int)
    let cj := (minor A [u] [j] : Int)
    let d := (overlapNum A u s : Int)
    let h := second A u s i j
    (-(44*m*c*cj) ≤ P*(c*cj-d*h) ∧ P*(c*cj-d*h) ≤ 44*m*c*cj) := by
  obtain ⟨band,bands⟩ := local_bands hus hm hk budget nn width floor supp close
  obtain ⟨t,ht,hut,_⟩ := close
  have cell := zero_cell hm hk budget nn (by omega) floor supp hut ht
  have cap : (k:Int)*minor A [u] [i] ≤ 2*(overlapNum A u s : Int) := by
    unfold InBand at band
    omega
  have gap := support_gap hm hk hn budget nn (by omega) floor supp u s i
  have entry := support_entry hm hk hn budget nn (by omega) floor supp s i
  have pt := unit_point hus i bands hm hk budget (by omega) (by omega) cap gap j hji
  have hp := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have hd : 0 < (overlapNum A u s : Int) :=
    Int.ofNat_pos.mpr (Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower (by omega) hk u s))
  have pos (v : Fin n) := Int.ofNat_pos.mpr (hm.minor_pos (by omega) hk u v)
  have rr := second_rough hus hm hk budget i j
  have hcap := entry_cap _ _ _ _ _ _ hp (Int.ofNat_nonneg _) nn (Int.ofNat_nonneg _)
    (by omega) entry cap
  exact unit_reduce _ (1000*e) _ _ _ _ _ hp (by omega) (pos i) (pos j) hd rr.1
    (Int.ofNat_nonneg _) (by omega) rr.2 hcap pt

end Minc
