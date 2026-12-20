import ClusterIntervals
import GapContradiction
import SmallTilt
import MarginSmall
import TiltSwap
import NearColumns

namespace Minc
variable {n k q ℓ : Nat} {A : Matrix n} {u s i : Fin n} {b : Int}

/-- A row in the intermediate level interval that is sparse in the
extreme column has a quadratic curvature gap from the extreme row. -/
theorem small_gap (hm : LocalMinimum A k q) (hk : 8 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (hb : 0 < b) (width : 500000000000000*b ≤ (per A:Int))
    (floor : 10^8*(per A:Int)^2 ≤ (k:Int)*b^2) (supp : SupportBand A k b)
    (hi : 0 < A u i) (branch : BetweenLevel A k u i b s)
    (pos : 0 < ℓ) (sparse : ℓ*A s i ≤ k) (scale : 10^6*(per A:Int)^2 ≤ (ℓ:Int)*b*b) :
    b*b ≤ 10^18*gapNum A u s := by
  unfold BetweenLevel level at branch
  have hus : u ≠ s := by
    intro eq
    subst s
    rw [show overlapNum A u u = per A from (laplace_row A u).symm] at branch
    omega
  have su : InBand A b s u := by unfold InBand; omega
  have hp := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have fl : (per A:Int)*per A ≤ (k:Int)*(b*b) := by
    have fl' := floor
    rw [show (10:Int)^8 = 100000000 by decide] at fl'
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul] at fl'
    have := Int.mul_pos hp hp
    omega
  have nn := Int.le_of_lt hb
  have hk' : 2 ≤ k := by omega
  have close : ColumnClose A b u s i := by
    obtain ⟨r,hr,sr,rs,ur,ru⟩ := near_of_band hus.symm hm hk' budget nn (by omega)
      fl su i (Or.inr hi)
    exact ⟨r,hr,ur,ru,sr,rs⟩
  have capS : (k:Int)*minor A [s] [i] ≤ 2*(per A:Int) := by
    have su' : InBand A (100*b) s u := by unfold InBand at su ⊢; omega
    have := zero_cell hm hk' budget nn (by omega) fl supp su' hi
    omega
  have sum : (k:Int)*(2*(per A:Int)-overlapNum A u s-overlapNum A s u) ≤ 2*(per A:Int) := by
    have h := Int.ofNat_le.mpr (overlap_lower_sum A u s hm (by omega) hus)
    simp only [Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int)=2 from rfl,
      Int.mul_add] at h
    rw [Int.mul_sub,Int.mul_sub,Int.mul_left_comm (k:Int) 2]
    omega
  have gap := gap_nonneg A u s hus
  have hw := margin_small (per A) k b (overlapNum A s u) (overlapNum A u s) (minor A [u] [i])
    hp (by omega) hb (Int.ofNat_pos.mpr (hm.minor_pos (by omega) hk' u i))
    (by omega) floor branch (by simpa only [gapNum,Int.pow_succ,Int.pow_zero,Int.one_mul] using gap) sum
  have neg : b*b ≤ 100*(-((k:Int)*tiltNum A u s i)) := by
    have h := tilt_swap A u s i hm (by omega) hus hi
    dsimp only at h
    rw [← Int.neg_sub (overlapNum A u s : Int) ((k:Int)*minor A [u] [i]), Int.mul_neg] at hw
    omega
  exact gap_contradiction (per A) k b (minor A [u] [i]) (minor A [s] [i]) (A s i)
    (tiltNum A u s i) ℓ (gapNum A u s) hp (by omega) hb (by omega)
    (Int.ofNat_nonneg _) (Int.ofNat_nonneg _) (Int.ofNat_nonneg _) gap (by omega) capS
    (by exact_mod_cast sparse) scale neg
    (small_tilt hus hm hk' hn budget nn (by omega) fl supp close)

end Minc
