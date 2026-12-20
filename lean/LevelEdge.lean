import LevelTilt
import LevelLink
import LevelScalar
import LevelAverage

namespace Minc
variable {n k q : Nat} {A : Matrix n} {v w z j : Fin n} {e : Int}

/-- On a shared support column, the difference of normalized minors
tracks the difference of the two overlap levels up to quadratic error. -/
theorem level_edge (hvw : v ≠ w) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (pv : 0 < A v j) (pw : 0 < A w j)
    (lo : (per A:Int)-2*e ≤ overlapNum A v z)
    (hi : (overlapNum A w z:Int) ≤ (per A:Int)+2*e) :
    let P := (per A:Int)
    let C := (k:Int)*minor A [v] [j]
    let D := (k:Int)*minor A [w] [j]
    let X := (overlapNum A v z:Int)
    let Y := (overlapNum A w z:Int);
    -((10:Int)^17*e*e) ≤ P*((C-D)-(X-Y)) ∧ P*((C-D)-(X-Y)) ≤ (10:Int)^17*e*e := by
  intro P C D X Y
  have edge := shared_band hm hk budget nn (by omega) floor supp pv pw
  obtain ⟨hv,hw⟩ := level_link hm hk budget nn (by omega) floor edge lo hi
  have avg := level_average A z v w (21000000*(10000*e)*(10000*e))
    (fun i pi => level_tilt hvw hm hk hn budget nn width floor supp hv hw pi)
  have vv : InBand A (100*e) v v := by
    unfold InBand
    rw [show overlapNum A v v = per A from (laplace_row A v).symm]
    omega
  have wv : InBand A (100*e) w v := by
    have h := shared_band hm hk budget nn (by omega) floor supp pw pv
    unfold InBand at h ⊢
    omega
  have term := level_tilt hvw hm hk hn budget nn width floor supp vv wv pv
  have kl := Int.mul_le_mul_of_nonneg_left term.1 (Int.ofNat_nonneg k)
  have kr := Int.mul_le_mul_of_nonneg_left term.2 (Int.ofNat_nonneg k)
  have p : 0 < P := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have sv := supp v j pv
  have sw := supp w j pw
  apply level_scalar P e (overlapNum A v w) X Y C D p nn edge hv hw
    (by unfold C P; omega) (by unfold D P; omega) _ avg (by unfold P; omega)
  simpa only [C,D,P,tiltNum,Int.mul_neg,Int.mul_sub,Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm] using And.intro kl kr

end Minc
