import Std

namespace Minc

/-- The product of two first-minor scales differs from P² by ≤ 3Pm. -/
private theorem second_product (P m x y : Int) (_hp : 0 < P) (hm : 0 ≤ m)
    (width : 1000*m ≤ P) (hx : P-m ≤ x ∧ x ≤ P+m)
    (hy : P-m ≤ y ∧ y ≤ P+m) :
    P*P-3*(P*m) ≤ x*y ∧ x*y ≤ P*P+3*(P*m) := by
  have lo := Int.mul_le_mul hx.1 hy.1 (by omega) (by omega)
  have hi := Int.mul_le_mul hx.2 hy.2 (by omega) (by omega)
  have w := Int.mul_le_mul_of_nonneg_left (show m ≤ P by omega) hm
  have z := Int.mul_nonneg hm hm
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_comm m P] at lo hi w
  omega

theorem second_scale (P m c b k d h : Int) (hp : 0 < P) (hm : 0 ≤ m)
    (_hc : 0 < c) (_hb : 0 < b) (hk : 0 < k) (hd : 0 < d) (_hh : 0 ≤ h)
    (width : 1000*m ≤ P) (bd : P-m ≤ d ∧ d ≤ P+m)
    (bc : P-m ≤ k*c ∧ k*c ≤ P+m) (bb : P-m ≤ k*b ∧ k*b ≤ P+m)
    (err : -(44*m*c*b) ≤ P*(c*b-d*h) ∧ P*(c*b-d*h) ≤ 44*m*c*b) :
    P-100*m ≤ k*k*h ∧ k*k*h ≤ P+100*m := by
  let A := k*c*(k*b)
  let Z := k*k*h
  have prod : P*P-3*(P*m) ≤ A ∧ A ≤ P*P+3*(P*m) :=
    second_product P m _ _ hp hm width bc bb
  have e₁ := Int.mul_le_mul_of_nonneg_left err.1 (Int.le_of_lt (Int.mul_pos hk hk))
  have e₂ := Int.mul_le_mul_of_nonneg_left err.2 (Int.le_of_lt (Int.mul_pos hk hk))
  have f : k*k*(44*m*c*b) = 44*(m*A) := by unfold A; ac_rfl
  have j : k*k*(P*(c*b-d*h)) = P*A-P*d*Z := by
    unfold A Z
    rw [Int.mul_sub, Int.mul_sub]
    congr 1 <;> ac_rfl
  rw [Int.mul_neg, f, j] at e₁
  rw [f, j] at e₂
  have lo := Int.mul_le_mul_of_nonneg_left prod.1 (Int.le_of_lt hp)
  have hi := Int.mul_le_mul_of_nonneg_left prod.2 (Int.le_of_lt hp)
  have mag := Int.mul_le_mul_of_nonneg_left prod.2 hm
  have up := Int.mul_le_mul_of_nonneg_left bd.2 (show 0 ≤ P-100*m by omega)
  have dn := Int.mul_le_mul_of_nonneg_left bd.1 (show 0 ≤ P+100*m by omega)
  have l := Int.mul_le_mul_of_nonneg_left up (Int.le_of_lt hp)
  have r := Int.mul_le_mul_of_nonneg_left dn (Int.le_of_lt hp)
  have w := Int.mul_le_mul_of_nonneg_right width (Int.mul_nonneg (Int.le_of_lt hp) hm)
  have z := Int.mul_nonneg hm (Int.mul_nonneg (Int.le_of_lt hp) hm)
  simp only [Int.mul_sub, Int.mul_add, Int.mul_left_comm P 3] at lo hi
  rw [Int.mul_add, Int.mul_left_comm m 3, Int.mul_left_comm m P P, Int.mul_comm m P] at mag
  rw [Int.mul_assoc 1000] at w
  rw [Int.mul_left_comm P (P-100*m) d, Int.mul_comm (P-100*m) (P*d)] at l
  rw [Int.mul_left_comm P (P+100*m) d, Int.mul_comm (P+100*m) (P*d)] at r
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_assoc 100,
    Int.mul_left_comm P 100, Int.mul_comm m P, Int.mul_left_comm P m m] at l r
  change P-100*m ≤ Z ∧ Z ≤ P+100*m
  constructor <;> apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hp hd) <;> simp only [Int.mul_add, Int.mul_sub] <;> omega

end Minc
