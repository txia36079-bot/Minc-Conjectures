import Ratio
import GapScale
import ChainBand

namespace Minc
variable {n k q : Nat} {A : Matrix n} {v w z : Fin n} {e : Int}

private theorem link_scalar (P e d X Y : Int) (hp : 0 < P) (nn : 0 ≤ e)
    (width : 100000*e ≤ P) (hd : -(10*e) ≤ d-P ∧ d-P ≤ 10*e)
    (hx : P-2*e ≤ X) (hy : Y ≤ P+2*e)
    (h : -(30*e*X) ≤ P*X-d*Y ∧ P*X-d*Y ≤ 30*e*X) :
    (-(100*e) ≤ X-P ∧ X-P ≤ 100*e) ∧ (-(100*e) ≤ Y-P ∧ Y-P ≤ 100*e) := by
  have pd : 0 < d := by omega
  have pm : 0 < P-30*e := by omega
  have rel : (P-30*e)*X ≤ d*Y := by rw [Int.sub_mul]; omega
  have cap : d ≤ P+10*e := by omega
  have sq := Int.mul_nonneg nn nn
  have w := Int.mul_le_mul_of_nonneg_right width nn
  rw [Int.mul_assoc 100000] at w
  have top : X ≤ P+100*e := by
    apply Int.le_of_mul_le_mul_left _ pm
    apply Int.le_trans rel
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left hy (Int.le_of_lt pd))
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_right cap (show 0 ≤ P+2*e by omega))
    simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_assoc 10,Int.mul_assoc 30,
      Int.mul_left_comm P 2,Int.mul_left_comm P 100,Int.mul_left_comm e 2,
      Int.mul_left_comm e 100,Int.mul_comm e P]
    omega
  have bot : P-100*e ≤ Y := by
    apply Int.le_of_mul_le_mul_left _ pd
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_right cap (show 0 ≤ P-100*e by omega))
    apply Int.le_trans _ (Int.le_trans
      (Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt pm)) rel)
    simp only [Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_assoc 10,Int.mul_assoc 30,
      Int.mul_left_comm P 2,Int.mul_left_comm P 100,Int.mul_left_comm e 2,
      Int.mul_left_comm e 100,Int.mul_comm e P]
    omega
  omega

/-- For two rows across an overlap level, only the directed band v→w is
needed to force both overlaps with the test row z close to that level. -/
theorem level_link (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A : Int)*per A ≤ (k:Int)*(e*e))
    (edge : InBand A (10*e) v w)
    (lo : (per A:Int)-2*e ≤ overlapNum A v z)
    (hi : (overlapNum A w z:Int) ≤ (per A:Int)+2*e) :
    InBand A (100*e) v z ∧ InBand A (100*e) w z := by
  by_cases eq : v = w
  · subst v; unfold InBand; omega
  have hp := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have hd : 0 < overlapNum A v w :=
    Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower (by omega) hk v w)
  have floor' : (per A : Int)*per A ≤ (k:Int)*(10*e*(10*e)) :=
    Int.le_trans floor (Int.mul_le_mul_of_nonneg_left
      (Int.mul_self_le_mul_self nn (by omega)) (Int.ofNat_nonneg k))
  have gs := gap_scale hm budget eq (by omega) (by omega) floor' edge
  rw [show 3*(10*e) = 30*e by omega] at gs
  apply link_scalar _ _ _ _ _ hp nn (by omega) edge lo hi
  apply chain_total _ _ _ _ (fun i => minor A [v] [i]) (fun i => minor A [w] [i]) (A z)
  intro i
  let x := (minor A [v] [i] : Int)
  have hx : 0 ≤ x := Int.ofNat_nonneg _
  have hy := Int.mul_nonneg (show 0 ≤ 30*e by omega) hx
  have bound : tiltNum A v w i * tiltNum A v w i ≤ 30*e*x*(30*e*x) := by
    apply Int.le_trans (tilt_bound A v w i eq hd)
    rw [show 30*e*x*(30*e*x) = 30*e*(30*e)*(x*x) by ac_rfl]
    exact Int.mul_le_mul_of_nonneg_right gs (Int.mul_nonneg hx hx)
  have l := chain_sq (-(tiltNum A v w i)) _ hy (by rw [Int.neg_mul_neg]; exact bound)
  have h := chain_sq _ _ hy bound
  change -(30*e*x) ≤ tiltNum A v w i ∧ tiltNum A v w i ≤ 30*e*x
  omega

end Minc
