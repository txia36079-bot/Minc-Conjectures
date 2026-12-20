import NearColumns
import LocalTilt

namespace Minc
variable {n k q : Nat} {A : Matrix n} {v w z i : Fin n} {e : Int}

/-- A column meeting a third row close to both reference rows admits
the local tilt estimate at ten times the original band width. -/
theorem level_tilt (hvw : v ≠ w) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (hv : InBand A (100*e) v z) (hw : InBand A (100*e) w z) (hi : 0 < A z i) :
    let P := (per A:Int)
    let c := (minor A [v] [i] : Int);
    -(21000000*(10000*e)*(10000*e)*c) ≤ P*tiltNum A v w i ∧
      P*tiltNum A v w i ≤ 21000000*(10000*e)*(10000*e)*c := by
  have wide (m : Int) (h : e ≤ m) : (per A:Int)*per A ≤ (k:Int)*(m*m) :=
    Int.le_trans floor (Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul h h nn (by omega)) (Int.ofNat_nonneg _))
  have both (r : Fin n) (hr : InBand A (100*e) r z) :
      InBand A (100*(10*e)) r z ∧ InBand A (100*(10*e)) z r := by
    have f : InBand A (100*(10*e)) r z := by unfold InBand at hr ⊢; omega
    refine ⟨f,?_⟩
    by_cases eq : r = z
    · subst r; exact f
    rw [show 100*(10*e) = 10*(100*e) by omega]
    exact reverse_band eq hm hk budget (by omega) (by omega) (wide _ (by omega)) hr
  have close : ColumnClose A (10*e) v w i :=
    ⟨z,hi,(both v hv).1,(both v hv).2,(both w hw).1,(both w hw).2⟩
  have big : SupportBand A k (10*e) := by
    intro r j h
    have := supp r j h
    omega
  have b := local_tilt hvw hm hk hn budget (by omega) (by omega) (wide _ (by omega)) big close
  dsimp only at b
  rw [show 1000*(10*e) = 10000*e by omega] at b
  exact b

end Minc
