import SharedBand
import ChainBand

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u t i : Fin n} {e : Int}

/-- Transfer support control across an overlap band, even if A u i = 0. -/
theorem zero_cell (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (nn : 0 ≤ e) (width : 500000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (band : InBand A (100*e) u t) (hi : 0 < A t i) :
    (per A : Int)-1000*e ≤ (k : Int)*minor A [u] [i] ∧
    (k : Int)*minor A [u] [i] ≤ (per A : Int)+1000*e := by
  have edge := supp t i hi
  by_cases eq : u = t
  · subst u; omega
  let P := (per A : Int)
  let d := (overlapNum A u t : Int)
  let X := (minor A [u] [i] : Int)
  let Y := (minor A [t] [i] : Int)
  have hp : 0 < P := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have hd : 0 < overlapNum A u t :=
    Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower (by omega) hk u t)
  have floor' : (per A : Int)*per A ≤ (k:Int)*(100*e*(100*e)) := by
    have h := Int.mul_le_mul (show e ≤ 100*e by omega) (show e ≤ 100*e by omega)
      nn (by omega)
    exact Int.le_trans floor (Int.mul_le_mul_of_nonneg_left h (Int.ofNat_nonneg k))
  have gs := gap_scale hm budget eq (by omega) (by omega) floor' band
  rw [show 3*(100*e) = 30*(10*e) by omega] at gs
  have hx : 0 ≤ X := Int.ofNat_nonneg _
  have hy := Int.mul_nonneg (show 0 ≤ 30*(10*e) by omega) hx
  have bound : tiltNum A u t i * tiltNum A u t i ≤
      30*(10*e)*X*(30*(10*e)*X) := by
    apply Int.le_trans (tilt_bound A u t i eq hd)
    rw [show 30*(10*e)*X*(30*(10*e)*X) = 30*(10*e)*(30*(10*e))*(X*X) by ac_rfl]
    exact Int.mul_le_mul_of_nonneg_right gs (Int.mul_nonneg hx hx)
  have lo := Int.mul_le_mul_of_nonneg_left
    (chain_sq (-(tiltNum A u t i)) _ hy (by rw [Int.neg_mul_neg]; exact bound))
    (Int.ofNat_nonneg k)
  have up := Int.mul_le_mul_of_nonneg_left (chain_sq _ _ hy bound) (Int.ofNat_nonneg k)
  change -(100*e) ≤ d-P ∧ d-P ≤ 100*e at band
  change P-e ≤ (k:Int)*Y ∧ (k:Int)*Y ≤ P+e at edge
  change 500000000000*e ≤ P at width
  change P-1000*e ≤ (k:Int)*X ∧ (k:Int)*X ≤ P+1000*e
  have tr : tiltNum A u t i = P*X-d*Y := rfl
  simp only [tr, Int.mul_neg, Int.mul_sub, Int.mul_left_comm (k:Int) P,
    Int.mul_left_comm (k:Int) d, Int.mul_left_comm (k:Int) (30*(10*e))] at lo up
  have h := chain_scalar P (10*e) d ((k:Int)*X) ((k:Int)*Y) hp (by omega)
    (by omega) (by omega) (by omega) (by omega)
  omega
end Minc
