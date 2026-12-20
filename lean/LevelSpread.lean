import LevelTilt
import LevelAverage

namespace Minc
variable {n k q : Nat} {A : Matrix n} {v w z : Fin n} {e : Int}

private theorem product_abs (x y e : Int) (nn : 0 ≤ e)
    (hx : -(100*e) ≤ x ∧ x ≤ 100*e) (hy : -(200*e) ≤ y ∧ y ≤ 200*e) :
    -(20000*(e*e)) ≤ x*y ∧ x*y ≤ 20000*(e*e) := by
  have aux (t : Int) (ht : 0 ≤ t) (top : t ≤ 100*e) :
      -(20000*(e*e)) ≤ t*y ∧ t*y ≤ 20000*(e*e) := by
    have low := Int.mul_le_mul_of_nonneg_left hy.1 ht
    have hi := Int.mul_le_mul_of_nonneg_left hy.2 ht
    have up := Int.mul_le_mul_of_nonneg_right top (show 0 ≤ 200*e by omega)
    rw [show 100*e*(200*e) = 20000*(e*e) by
      rw [show (20000:Int) = 100*200 by decide]; ac_rfl] at up
    rw [Int.mul_neg] at low
    omega
  by_cases sign : 0 ≤ x
  · exact aux x sign hx.2
  have h := aux (-x) (by omega) (by omega)
  rw [Int.neg_mul] at h
  omega

private theorem spread_scalar (P X Y d e : Int)
    (hp : 0 < P) (nn : 0 ≤ e) (width : 1000*e ≤ P)
    (hv : -(100*e) ≤ X-P ∧ X-P ≤ 100*e)
    (hw : -(100*e) ≤ Y-P ∧ Y-P ≤ 100*e)
    (avg : -(21000000*(10000*e)*(10000*e)*X) ≤ P*(P*X-d*Y) ∧
      P*(P*X-d*Y) ≤ 21000000*(10000*e)*(10000*e)*X) :
    -((10:Int)^17*e*e) ≤ P*((d-P)-(X-Y)) ∧ P*((d-P)-(X-Y)) ≤ (10:Int)^17*e*e := by
  have sq := Int.mul_nonneg nn nn
  have y : 0 < Y := by omega
  have top := Int.mul_le_mul_of_nonneg_right (show X ≤ 2*Y by omega) sq
  have sy := Int.mul_nonneg (Int.le_of_lt y) sq
  have cap : 21000000*(10000*e)*(10000*e)*X ≤ 4200000000000000*(Y*(e*e)) := by
    rw [show 21000000*(10000*e)*(10000*e)*X = 2100000000000000*(X*(e*e)) by
      rw [show (2100000000000000:Int) = 21000000*10000*10000 by decide]; ac_rfl]
    rw [Int.mul_assoc 2] at top
    omega
  have err := product_abs (P-Y) (X-Y) e nn (by omega) (by omega)
  have l := Int.mul_le_mul_of_nonneg_left err.1 (Int.le_of_lt hp)
  have r := Int.mul_le_mul_of_nonneg_left err.2 (Int.le_of_lt hp)
  have p := Int.mul_le_mul_of_nonneg_right (show P ≤ 2*Y by omega) sq
  rw [Int.mul_assoc 2] at p
  rw [Int.mul_neg,Int.mul_left_comm P 20000] at l
  rw [Int.mul_left_comm P 20000] at r
  have eq : Y*(P*((d-P)-(X-Y))) = P*((P-Y)*(X-Y)) - P*(P*X-d*Y) := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have value : Y*((10:Int)^17*e*e) = 100000000000000000*(Y*(e*e)) := by
    rw [show (10:Int)^17 = 100000000000000000 by decide]
    ac_rfl
  constructor
  · apply Int.le_of_mul_le_mul_left _ y
    rw [eq,Int.mul_neg,value]
    omega
  · apply Int.le_of_mul_le_mul_left _ y
    rw [eq,value]
    omega

theorem level_spread (hvw : v ≠ w) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (hv : InBand A (100*e) v z) (hw : InBand A (100*e) w z) :
    let X := (overlapNum A v z:Int)
    let Y := (overlapNum A w z:Int)
    let P := (per A:Int)
    let d := (overlapNum A v w:Int);
    -((10:Int)^17*e*e) ≤ P*((d-P)-(X-Y)) ∧ P*((d-P)-(X-Y)) ≤ (10:Int)^17*e*e := by
  have avg := level_average A z v w (21000000*(10000*e)*(10000*e))
    (fun i pi => level_tilt hvw hm hk hn budget nn width floor supp hv hw pi)
  exact spread_scalar _ _ _ _ _ (Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))) nn
    (by omega) hv hw avg

theorem level_spread_all (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (hv : InBand A (100*e) v z) (hw : InBand A (100*e) w z) :
    let X := (overlapNum A v z:Int)
    let Y := (overlapNum A w z:Int)
    let P := (per A:Int)
    let d := (overlapNum A v w:Int);
    -((10:Int)^17*e*e) ≤ P*((d-P)-(X-Y)) ∧ P*((d-P)-(X-Y)) ≤ (10:Int)^17*e*e := by
  by_cases h : v = w
  · subst w
    have pos := Int.mul_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10^17 by decide) nn) nn
    have diag : overlapNum A v v = per A := (laplace_row A v).symm
    simp only [diag,Int.sub_self,Int.mul_zero]
    omega
  exact level_spread h hm hk hn budget nn width floor supp hv hw

end Minc
