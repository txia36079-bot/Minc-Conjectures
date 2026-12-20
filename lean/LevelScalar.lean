import Std

namespace Minc

private theorem level_term (P e d C D : Int) (hp : 0 < P) (he : 0 ≤ e)
    (width : 1000*e ≤ P) (cap : C-P ≤ 100*e)
    (bound : -(21000000*(10000*e)*(10000*e)*C) ≤ P*(P*C-d*D) ∧
      P*(P*C-d*D) ≤ 21000000*(10000*e)*(10000*e)*C) :
    -(4200000000000000*(e*e)) ≤ P*C-d*D ∧ P*C-d*D ≤ 4200000000000000*(e*e) := by
  have n := Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int) ≤ 21000000)
    (show 0 ≤ 10000*e by omega)) (show 0 ≤ 10000*e by omega)
  have hi := Int.mul_le_mul_of_nonneg_left (show C ≤ 2*P by omega) n
  rw [show 21000000*(10000*e)*(10000*e)*(2*P) = P*(4200000000000000*(e*e)) by
    rw [show (4200000000000000:Int) = 21000000*10000*10000*2 by decide]
    ac_rfl] at hi
  constructor
  · apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_neg]
    omega
  · exact Int.le_of_mul_le_mul_left (Int.le_trans bound.2 hi) hp

private theorem level_product (e a b : Int) (he : 0 ≤ e)
    (ha : -(10*e) ≤ a ∧ a ≤ 10*e) (hb : -(101*e) ≤ b ∧ b ≤ 101*e) :
    -(1010*(e*e)) ≤ a*b ∧ a*b ≤ 1010*(e*e) := by
  have l (x : Int) (hx : 0 ≤ x) (h : x ≤ 10*e) :
      -(1010*(e*e)) ≤ x*b ∧ x*b ≤ 1010*(e*e) := by
    have top := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ 101*e by omega)
    rw [show 10*e*(101*e) = 1010*(e*e) by rw [show (1010:Int) = 10*101 by decide]; ac_rfl] at top
    have lo := Int.mul_le_mul_of_nonneg_left hb.1 hx
    rw [Int.mul_neg] at lo
    exact ⟨by omega, Int.le_trans (Int.mul_le_mul_of_nonneg_left hb.2 hx) top⟩
  by_cases sign : 0 ≤ a
  · exact l a sign ha.2
  have h := l (-a) (by omega) (by omega)
  rw [Int.neg_mul] at h
  omega

/-- Comparing two columns cancels the common first-order overlap term. -/
theorem level_scalar (P e d X Y C D : Int) (hp : 0 < P) (he : 0 ≤ e)
    (hd : -(10*e) ≤ d-P ∧ d-P ≤ 10*e)
    (hx : -(100*e) ≤ X-P ∧ X-P ≤ 100*e)
    (hy : -(100*e) ≤ Y-P ∧ Y-P ≤ 100*e)
    (hc : -e ≤ C-P ∧ C-P ≤ e) (hd' : -e ≤ D-P ∧ D-P ≤ e)
    (b : -(21000000*(10000*e)*(10000*e)*C) ≤ P*(P*C-d*D) ∧
      P*(P*C-d*D) ≤ 21000000*(10000*e)*(10000*e)*C)
    (f : -(21000000*(10000*e)*(10000*e)*X) ≤ P*(P*X-d*Y) ∧
      P*(P*X-d*Y) ≤ 21000000*(10000*e)*(10000*e)*X)
    (width : 1000*e ≤ P) :
    -((10:Int)^17*e*e) ≤ P*((C-D)-(X-Y)) ∧ P*((C-D)-(X-Y)) ≤ (10:Int)^17*e*e := by
  have c := level_term P e d C D hp he width (by omega) b
  have x := level_term P e d X Y hp he width hx.2 f
  have p := level_product e (d-P) (D-Y) he hd (by omega)
  have nn := Int.mul_nonneg he he
  rw [show (10:Int)^17 = 100000000000000000 by decide, Int.mul_assoc]
  simp only [Int.mul_sub, Int.sub_mul] at p ⊢
  omega

end Minc
