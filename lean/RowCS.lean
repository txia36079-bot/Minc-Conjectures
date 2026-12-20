import Std

namespace Minc

private theorem row_unpow (x b : Int) (hb : 0 ≤ b) (sq : x^2 ≤ b^2) : x ≤ b := by
  apply Int.le_of_not_gt
  intro h
  have p := Int.mul_lt_mul_of_pos_left h (Int.lt_of_le_of_lt hb h)
  have q := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h) hb
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul] at sq
  omega

/-- Scalar transfer of an orthogonal error bound by the Schur
Cauchy–Schwarz inequality. Only an upper bound for z is required. -/
theorem row_cs (P r e B C a b f x y z : Int)
    (hp : 0 < P) (hr : 0 ≤ r) (width : 1000*r ≤ P) (he : 0 ≤ e)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (ha : 0 < a) (lower : P ≤ 2*a) (upper : a ≤ 2*P)
    (hb : 0 ≤ b) (cap : b ≤ 2*P) (hf : 0 ≤ f) (gap : f ≤ 1000*r*r)
    (hx : -(B*e) ≤ x ∧ x ≤ B*e) (hz : P*z ≤ C*e*e)
    (cs : (b*x-a*y)^2 ≤ f*(x*x+a*z)) :
    -(10*(B+C))*e ≤ y ∧ y ≤ 10*(B+C)*e := by
  have pp := Int.le_of_lt hp
  have bn : 0 ≤ B := by omega
  have cn : 0 ≤ C := by omega
  have be := Int.mul_nonneg bn he
  have ce := Int.mul_nonneg cn he
  have ee := Int.mul_nonneg he he
  have cee := Int.mul_nonneg ce he
  have xsq : x*x ≤ B*e*(B*e) := by
    by_cases sign : 0 ≤ x
    · exact Int.mul_self_le_mul_self sign hx.2
    · have h := Int.mul_self_le_mul_self (show 0 ≤ -x by omega) (show -x ≤ B*e by omega)
      rwa [Int.neg_mul_neg] at h
  have az : a*z ≤ 2*(C*e*e) := by
    by_cases pos : 0 ≤ z
    · have h := Int.mul_le_mul_of_nonneg_right upper pos
      rw [Int.mul_assoc 2] at h
      omega
    · have h := Int.mul_le_mul_of_nonneg_left (show z ≤ 0 by omega) (Int.le_of_lt ha)
      rw [Int.mul_zero] at h
      omega
  let L := (B+C)*e
  have ln : 0 ≤ L := Int.mul_nonneg (by omega) he
  have energy : x*x+a*z ≤ L*L := by
    have term := Int.mul_le_mul_of_nonneg_right hB cee
    rw [Int.one_mul,show B*(C*e*e) = B*e*(C*e) by ac_rfl] at term
    have nn := Int.mul_nonneg ce ce
    unfold L
    rw [Int.add_mul B C e, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (C*e) (B*e)]
    omega
  have fp : f ≤ P*P := by
    have h := Int.mul_le_mul width (show r ≤ P by omega) hr pp
    exact Int.le_trans gap h
  have upperSq : (b*x-a*y)^2 ≤ (P*L)^2 := by
    apply Int.le_trans cs
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left energy hf)
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_right fp (Int.mul_nonneg ln ln))
    rw [show (P*L)^2 = P*P*(L*L) by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl]
    exact Int.le_refl _
  have pu := Int.mul_nonneg pp ln
  have right := row_unpow _ _ pu upperSq
  have left := row_unpow (-(b*x-a*y)) _ pu (by
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.neg_mul_neg] at upperSq ⊢
    exact upperSq)
  have le : B*e ≤ L := by unfold L; rw [Int.add_mul]; omega
  have bound := Int.mul_le_mul cap le be (by omega)
  rw [Int.mul_assoc 2] at bound
  have bx₁ := Int.mul_le_mul_of_nonneg_left hx.1 hb
  have bx₂ := Int.mul_le_mul_of_nonneg_left hx.2 hb
  rw [Int.mul_neg] at bx₁
  have c := Int.mul_le_mul_of_nonneg_right lower ln
  rw [Int.mul_assoc 2] at c
  rw [Int.neg_mul,Int.mul_assoc 10]
  change -(10*L) ≤ y ∧ y ≤ 10*L
  constructor <;> apply Int.le_of_mul_le_mul_left _ ha <;>
    simp only [Int.mul_neg,Int.mul_left_comm a 10] <;> omega

end Minc
