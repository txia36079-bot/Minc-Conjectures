import Std

namespace Minc

/-- An oversized X supplies its own rational test point. Taking D = |X|
and S = 8000 B avoids square roots and also works when W = 0. -/
theorem rational_optimize (B W X : Int) (hb : 0 < B) (hw : 0 ≤ W)
    (test : ∀ D S : Int, 0 < D → S*S*W ≤ D*D*B →
      -(4000*D*B) ≤ S*X ∧ S*X ≤ 4000*D*B) :
    X*X ≤ 64000000*B*W := by
  apply Int.le_of_not_gt
  intro bad
  have pos : 0 < X*X := Int.lt_of_le_of_lt
    (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt hb)) hw) bad
  have feasible : (8000*B)*(8000*B)*W ≤ X*X*B := by
    calc
      _ = 64000000*B*W*B := by
        rw [show (64000000 : Int) = 8000*8000 by rfl]
        ac_rfl
      _ ≤ _ := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt bad) (Int.le_of_lt hb)
  by_cases hx : 0 < X
  · have h := (test X (8000*B) hx feasible).2
    rw [Int.mul_assoc, Int.mul_assoc 4000, Int.mul_comm X B] at h
    have := Int.mul_pos hb hx
    omega
  · have hn : X ≠ 0 := by intro e; simp [e] at pos
    have nx : 0 < -X := by omega
    have h := (test (-X) (8000*B) nx (by rw [Int.neg_mul_neg]; exact feasible)).1
    rw [Int.mul_assoc 4000, Int.neg_mul, Int.mul_neg, Int.neg_neg,
      Int.mul_assoc 8000, Int.mul_comm X B] at h
    have z := Int.mul_pos hb nx
    rw [Int.mul_neg] at z
    omega

end Minc
