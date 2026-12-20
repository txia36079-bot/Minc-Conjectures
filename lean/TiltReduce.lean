import Std

namespace Minc

/-- Absorb the row mass into the quadratic error at small band width. -/
theorem tilt_reduce (P m c T Y y : Int) (hp : 0 < P) (hc : 0 < c)
    (hm : 0 ≤ m) (width : 100000000*m ≤ P) (mass : P*y ≤ 20000000*m*m)
    (yb : -y ≤ Y ∧ Y ≤ y)
    (err : -(21*m*c*(y+3*m)) ≤ P*(T-c*Y) ∧ P*(T-c*Y) ≤ 21*m*c*(y+3*m)) :
    -(21000000*m*m*c) ≤ P*T ∧ P*T ≤ 21000000*m*m*c := by
  have y0 : 0 ≤ y := by omega
  have w := Int.mul_le_mul_of_nonneg_right width y0
  have mn := Int.mul_nonneg hm hm
  rw [Int.mul_assoc] at w mass
  have bound : P*y + 21*m*(y+3*m) ≤ 21000000*m*m := by
    rw [Int.mul_assoc 21, Int.mul_add m,Int.mul_left_comm m 3,Int.mul_assoc 21000000]
    omega
  have all := Int.mul_le_mul_of_nonneg_right bound (Int.le_of_lt hc)
  rw [Int.add_mul,Int.mul_right_comm (21*m)] at all
  have pos := Int.le_of_lt (Int.mul_pos hp hc)
  have lo := Int.mul_le_mul_of_nonneg_left yb.1 pos
  have hi := Int.mul_le_mul_of_nonneg_left yb.2 pos
  rw [Int.mul_neg,Int.mul_right_comm P c y] at lo
  rw [Int.mul_right_comm P c y] at hi
  rw [Int.mul_sub,← Int.mul_assoc P c Y] at err
  omega

end Minc
