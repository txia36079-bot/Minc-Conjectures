import Std

namespace Minc

private theorem cubic_upper (A B C D e : Int) (ha : 0 < A) (he : 0 < e)
    (hb : -(A*e) ≤ B ∧ B ≤ A*e)
    (hc : -(A*e^2) ≤ C ∧ C ≤ A*e^2)
    (lag : (A*(2*e)*(2*e)+2*B*(2*e)+C)^2 ≥
      (A*(2*e)+B)*(A*(2*e)^3+3*B*(2*e)*(2*e)+3*C*(2*e)+D)) :
    D ≤ 1000*A*e^3 := by
  let Q := A*(2*e)*(2*e)+2*B*(2*e)+C
  let F := A*(2*e)^3+3*B*(2*e)*(2*e)+3*C*(2*e)+D
  let R := A*(2*e)+B
  let W := A*e^2
  let V := A*e^3
  have pw : 0 < W := Int.mul_pos ha (Int.pow_pos he)
  have pv : 0 < V := Int.mul_pos ha (Int.pow_pos he)
  have hp := Int.mul_pos ha he
  have hr : A*e ≤ R := by
    unfold R
    rw [Int.mul_left_comm A 2]
    omega
  have we : W = A*e*e := by
    unfold W
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
  have ve : V = W*e := by
    unfold V W
    rw [Int.pow_succ, Int.mul_assoc]
  have be : -W ≤ B*e ∧ B*e ≤ W := by
    have lo := Int.mul_le_mul_of_nonneg_right hb.1 (Int.le_of_lt he)
    rw [Int.neg_mul] at lo
    rw [we]
    exact ⟨lo,Int.mul_le_mul_of_nonneg_right hb.2 (Int.le_of_lt he)⟩
  change -W ≤ C ∧ C ≤ W at hc
  have qq : Q*Q ≤ (9*W)*(9*W) := by
    have q : -(9*W) ≤ Q ∧ Q ≤ 9*W := by
      unfold Q
      rw [show A*(2*e)*(2*e) = 4*W by rw [we,show (4:Int) = 2*2 by decide]; ac_rfl,
        show 2*B*(2*e) = 4*(B*e) by rw [show (4:Int) = 2*2 by decide]; ac_rfl]
      omega
    by_cases pos : 0 ≤ Q
    · exact Int.mul_le_mul q.2 q.2 pos (by omega)
    have up : -Q ≤ 9*W := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using
      Int.mul_le_mul up up (by omega) (by omega)
  have f : F ≤ 81*V := by
    by_cases pos : 0 ≤ F
    · apply Int.le_of_mul_le_mul_left _ hp
      change Q^2 ≥ R*F at lag
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul] at lag
      apply Int.le_trans (Int.mul_le_mul_of_nonneg_right hr pos)
      apply Int.le_trans lag
      rw [show A*e*(81*V) = 9*W*(9*W) by
        rw [ve, we, show (81:Int) = 9*9 by decide]; ac_rfl]
      exact qq
    omega
  have b2 := Int.mul_le_mul_of_nonneg_right be.1 (Int.le_of_lt he)
  have c1 := Int.mul_le_mul_of_nonneg_right hc.1 (Int.le_of_lt he)
  rw [Int.neg_mul, ← ve] at b2 c1
  unfold F at f
  rw [show A*(2*e)^3 = 8*V by
        rw [ve,we,show (2*e)^3 = 2*e*(2*e)*(2*e) by
          simp only [Int.pow_succ,Int.pow_zero,Int.one_mul], show (8:Int) = 2*2*2 by decide]
        ac_rfl,
      show 3*B*(2*e)*(2*e) = 12*(B*e*e) by rw [show (12:Int) = 3*2*2 by decide]; ac_rfl,
      show 3*C*(2*e) = 6*(C*e) by rw [show (6:Int) = 3*2 by decide]; ac_rfl] at f
  rw [Int.mul_assoc 1000]
  change D ≤ 1000*V
  omega

/-- The two signed evaluations of Laguerre's inequality suffice to control
the cubic coefficient from the first three coefficients. -/
theorem cubic_estimate (A B C D e : Int) (ha : 0 < A) (he : 0 < e)
    (hb : -A*e ≤ B ∧ B ≤ A*e) (hc : -A*e^2 ≤ C ∧ C ≤ A*e^2)
    (lag : ∀ m n : Int, (A*m*m+2*B*m*n+C*n*n)^2 ≥
      (A*m+B*n)*(A*m^3+3*B*m*m*n+3*C*m*n*n+D*n^3)) :
    -1000*A*e^3 ≤ D ∧ D ≤ 1000*A*e^3 := by
  rw [Int.neg_mul] at hb hc
  have pos := lag (2*e) 1
  have neg := lag (-(2*e)) 1
  simp only [Int.mul_one, show (1:Int)^3 = 1 by decide] at pos neg
  refine ⟨?_, cubic_upper A B C D e ha he hb hc pos⟩
  have lower : -D ≤ 1000*A*e^3 := by
    apply cubic_upper A (-B) C (-D) e ha he (by omega) hc
    rw [show A*(2*e)+ -B = -(A*(-(2*e))+B) by rw [Int.mul_neg]; omega,
        show A*(2*e)^3+3*(-B)*(2*e)*(2*e)+3*C*(2*e)+ -D =
          -(A*(-(2*e))^3+3*B*(-(2*e))*(-(2*e))+3*C*(-(2*e))+D) by
          simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
          omega,
        Int.neg_mul]
    simpa only [Int.mul_neg, Int.neg_mul, Int.neg_neg] using neg
  rw [Int.neg_mul, Int.neg_mul]
  omega

end Minc
