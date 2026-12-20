import Std

namespace Minc

private theorem point_abs (x y : Int) (hy : 0 ≤ y) (h : x*x ≤ y*y) :
    -y ≤ x ∧ x ≤ y := by
  have upper (w : Int) (hw : w*w ≤ y*y) : w ≤ y := by
    apply Int.le_of_not_gt
    intro bad
    have a := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt bad) hy
    have b := Int.mul_lt_mul_of_pos_left bad (Int.lt_of_le_of_lt hy bad)
    omega
  have lo := upper (-x) (by simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using h)
  exact ⟨by omega,upper x h⟩

/-- Remove the squares in the coordinate estimates. The numerical width
ensures that three times the quadratic error constant fits inside P m. -/
theorem point_root (P m U c G g L R : Int)
    (hp : 0 < P) (hu : 0 < U) (hc : 0 < c) (hm : 0 ≤ m)
    (hG : 0 ≤ G) (hg : 0 ≤ g) (sq : G ≤ g*g) (width : 5000000000*m ≤ P)
    (left : P*P*(L*L) ≤ 400*(m*m)*(U*U)*G)
    (right : let C := 440*440*8000*m*m
             (P*P*R)^2 ≤ 8*C*C*U*U*c*c*G) :
    (-(20*m*U*g) ≤ P*L ∧ P*L ≤ 20*m*U*g) ∧
    (-(P*U*c*m*g) ≤ P*P*R ∧ P*P*R ≤ P*U*c*m*g) := by
  have uu := Int.le_of_lt hu
  have cc := Int.le_of_lt hc
  have mm := Int.mul_nonneg hm hm
  constructor
  · apply point_abs _ _ (Int.mul_nonneg (Int.mul_nonneg
      (Int.mul_nonneg (by decide) hm) uu) hg)
    calc
      _ = P*P*(L*L) := by ac_rfl
      _ ≤ 400*(m*m)*(U*U)*G := left
      _ ≤ 400*(m*m)*(U*U)*(g*g) := Int.mul_le_mul_of_nonneg_left sq
        (Int.mul_nonneg (Int.mul_nonneg (by decide) mm) (Int.mul_nonneg uu uu))
      _ = _ := by rw [show (400 : Int) = 20*20 by decide]; ac_rfl
  · let C := 440*440*8000*m*m
    have cn : 0 ≤ C := Int.mul_nonneg (Int.mul_nonneg
      (show (0 : Int) ≤ 440*440*8000 by decide) hm) hm
    have bound : 3*C ≤ P*m := by
      unfold C
      rw [← Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_right (by omega) hm
    have ce : 8*C*C ≤ P*m*(P*m) := by
      have le := Int.mul_le_mul bound bound (Int.mul_nonneg (by decide) cn)
        (Int.mul_nonneg (Int.le_of_lt hp) hm)
      have e : 3*C*(3*C) = 9*(C*C) := by
        rw [show (9 : Int) = 3*3 by decide]; ac_rfl
      rw [e] at le
      have := Int.mul_nonneg cn cn
      rw [Int.mul_assoc]
      omega
    have cf := Int.mul_le_mul ce sq hG
      (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hp) hm)
        (Int.mul_nonneg (Int.le_of_lt hp) hm))
    have e := Int.mul_le_mul_of_nonneg_right cf
      (Int.mul_nonneg (Int.mul_nonneg uu uu) (Int.mul_nonneg cc cc))
    apply point_abs _ _ (Int.mul_nonneg (Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hp) uu) cc) hm) hg)
    calc
      _ = (P*P*R)^2 := by rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]
      _ ≤ 8*C*C*U*U*c*c*G := right
      _ = 8*C*C*G*(U*U*(c*c)) := by ac_rfl
      _ ≤ P*m*(P*m)*(g*g)*(U*U*(c*c)) := e
      _ = _ := by ac_rfl

end Minc
