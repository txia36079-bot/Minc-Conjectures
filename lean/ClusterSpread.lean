import IntervalRows
import LevelSpread

namespace Minc
variable {n k q : Nat} {A : Matrix n} {e L h : Int} {u v w : Fin n}

theorem cluster_error (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (lower : 10^17*e*e ≤ (per A:Int)*L)
    (hv : -e ≤ level A u v ∧ level A u v ≤ e)
    (hw : -e ≤ level A u w ∧ level A u w ≤ e) :
    -L ≤ level A w v - (level A u v - level A u w) ∧
      level A w v - (level A u v - level A u w) ≤ L := by
  have a : InBand A (100*e) v u := by unfold InBand; unfold level at hv; omega
  have b : InBand A (100*e) w u := by unfold InBand; unfold level at hw; omega
  have p := level_spread_all hm hk hn budget nn width floor supp a b
  have hp := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  unfold level
  rw [show (overlapNum A v u:Int)-per A-((overlapNum A w u:Int)-per A) =
    (overlapNum A v u:Int)-overlapNum A w u by omega]
  constructor
  · apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_neg]
    exact Int.le_trans (Int.neg_le_neg lower) p.1
  · exact Int.le_of_mul_le_mul_left (Int.le_trans p.2 lower) hp

/-- A cluster of overlap levels of diameter h has directed pairwise
overlaps in the band of width h + L. -/
theorem cluster_spread (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (lower : 10^17*e*e ≤ (per A:Int)*L)
    (hv : -e ≤ level A u v ∧ level A u v ≤ e)
    (hw : -e ≤ level A u w ∧ level A u w ≤ e)
    (diam : -h ≤ level A u v-level A u w ∧ level A u v-level A u w ≤ h) :
    InBand A (h+L) v w := by
  have err := cluster_error hm hk hn budget nn width floor supp lower hv hw
  change -(h+L) ≤ level A w v ∧ level A w v ≤ h+L
  omega

end Minc
