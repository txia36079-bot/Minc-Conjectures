import Std

namespace Minc
private theorem prod_bound (x y a b : Int) (hx : -a ≤ x ∧ x ≤ a)
    (hy : -b ≤ y ∧ y ≤ b) : x*y ≤ a*b := by
  by_cases h : 0 ≤ y
  · exact Int.mul_le_mul hx.2 hy.2 h (by omega)
  have hh := Int.mul_le_mul (show -x ≤ a by omega) (show -y ≤ b by omega)
    (by omega : 0 ≤ -y) (by omega : 0 ≤ a)
  simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using hh

theorem quartic_lower (A B C D E e : Int) (ha : 0 < A) (he : 0 < e)
    (hb : -(A*e) ≤ B ∧ B ≤ A*e)
    (hc : -(A*e^2) ≤ C ∧ C ≤ A*e^2)
    (hd : -(A*e^3) ≤ D ∧ D ≤ A*e^3)
    (h : (3*C*(4*e)-A*(4*e)^3)*(A*(4*e)^4-6*C*(4*e)^2+E) -
      (D-3*B*(4*e)^2)*(4*D*(4*e)-4*B*(4*e)^3) ≤ 0) :
    -(10000*A*e^4) ≤ E := by
  apply Int.le_of_not_gt
  intro bad
  have e2 := Int.mul_pos he he
  have e3 := Int.mul_pos e2 he
  have p := Int.mul_pos ha e3
  have q := Int.mul_pos p he
  have b2 := Int.mul_le_mul_of_nonneg_right hb.2 (Int.le_of_lt e2)
  have b1 := Int.mul_le_mul_of_nonneg_right hb.1 (Int.le_of_lt e2)
  have c2 := Int.mul_le_mul_of_nonneg_right hc.2 (Int.le_of_lt he)
  have c1 := Int.mul_le_mul_of_nonneg_right hc.1 (Int.le_of_lt e2)
  have b3 := Int.mul_le_mul_of_nonneg_right hb.2 (Int.le_of_lt e3)
  have b0 := Int.mul_le_mul_of_nonneg_right hb.1 (Int.le_of_lt e3)
  have d1 := Int.mul_le_mul_of_nonneg_right hd.1 (Int.le_of_lt he)
  have d2 := Int.mul_le_mul_of_nonneg_right hd.2 (Int.le_of_lt he)
  let X := A*(4*e)^3-3*C*(4*e)
  let Y := -(A*(4*e)^4-6*C*(4*e)^2+E)
  let U := D-3*B*(4*e)^2
  let V := 4*D*(4*e)-4*B*(4*e)^3
  have z : X*Y ≤ U*V := by
    unfold X Y U V
    rw [Int.mul_neg, ← Int.neg_mul, Int.neg_sub]
    omega
  clear h
  let a := A*(e*e*e)
  let b := A*(e*e*e)*e
  have bounds : 50*a ≤ X ∧ 9000*b ≤ Y ∧ (- (50*a) ≤ U ∧ U ≤ 50*a) ∧
      (-(300*b) ≤ V ∧ V ≤ 300*b) := by
    unfold a b X Y U V
    have f (x y : Int) : x*(4*y) = 4*(x*y) := by ac_rfl
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul] at *
    rw [show A*(4*e*(4*e)*(4*e)) = 64*(A*(e*e*e)) by rw [show (64:Int)=4*4*4 by decide]; ac_rfl,
        show A*(4*e*(4*e)*(4*e)*(4*e)) = 256*(A*(e*e*e*e)) by rw [show (256:Int)=4*4*4*4 by decide]; ac_rfl]
    simp only [Int.mul_assoc, f] at *
    omega
  have ab := Int.mul_pos p q
  have low := Int.mul_le_mul bounds.1 bounds.2.1 (by unfold b; omega)
    (by have := bounds.1; unfold a at *; omega)
  have f := Int.le_trans low (Int.le_trans z (prod_bound _ _ _ _ bounds.2.2.1 bounds.2.2.2))
  rw [Int.mul_assoc 50,Int.mul_assoc 50,Int.mul_left_comm a 9000,Int.mul_left_comm a 300] at f
  unfold a b at f
  omega

end Minc
