import Std

namespace Minc

private theorem margin_product (b x y : Int) (hb : 0 < b)
    (hx : b ≤ 32*x) (hy : 3*b ≤ 4*y) : 3*(b*b) ≤ 128*(x*y) := by
  have l := Int.mul_le_mul hx hy (by omega) (by omega)
  rw [Int.mul_left_comm b 3, show 32*x*(4*y) = 128*(x*y) by
    rw [show (128:Int) = 32*4 by rfl]; ac_rfl] at l
  exact l

/-- A moderate deviation in the opposite overlap gives a strict
quadratic margin for either sign of the support extremum. -/
theorem margin_small (P k b X d c : Int)
    (hp : 0 < P) (hk : 0 < k) (hb : 0 < b) (hc : 0 < c)
    (width : 1000*b ≤ P) (floor : 10^8*P^2 ≤ k*b^2)
    (branch : (k*c=P+b ∧ b ≤ -16*(X-P) ∧ -16*(X-P) ≤ 2*b) ∨
      (k*c=P-b ∧ b ≤ 16*(X-P) ∧ 16*(X-P) ≤ 2*b))
    (gap : 0 ≤ P^2-d*X) (sum : k*(2*P-d-X) ≤ 2*P) :
    b*b ≤ 100*((d-P)*(k*c-d)-2*c*d) := by
  simp only [show (10:Int)^8 = 100000000 by decide,Int.pow_succ,Int.pow_zero,Int.one_mul]
    at floor gap
  have bp := Int.mul_le_mul_of_nonneg_left (show b ≤ P by omega) (Int.le_of_lt hb)
  have kb : 100000000*P ≤ k*b := by
    apply Int.le_of_mul_le_mul_right _ hp
    rw [Int.mul_assoc 100000000,Int.mul_assoc k]
    exact Int.le_trans floor (Int.mul_le_mul_of_nonneg_left bp (Int.le_of_lt hk))
  have low : 100*(2*P-d-X) ≤ b := by
    apply Int.le_of_mul_le_mul_left _ hk
    rw [Int.mul_left_comm k 100]
    omega
  have hd : 0 < d := by omega
  have half : P ≤ 2*d := by omega
  have cap : d ≤ 2*P := by
    have px : 0 < X := by omega
    apply Int.le_of_mul_le_mul_right _ px
    have l := Int.mul_le_mul_of_nonneg_left (show P ≤ 2*X by omega) (Int.le_of_lt hp)
    rw [Int.mul_left_comm P 2] at l
    rw [Int.mul_assoc 2]
    omega
  have small : 1000000*(c*d) ≤ b*b := by
    have t := Int.mul_le_mul (show k*c ≤ 2*P by omega) cap
      (Int.le_of_lt hd) (by omega)
    rw [Int.mul_assoc k, show 2*P*(2*P) = 4*(P*P) by
      rw [show (4:Int)=2*2 by rfl]; ac_rfl] at t
    apply Int.le_of_mul_le_mul_left _ hk
    rw [Int.mul_left_comm k 1000000]
    have := Int.mul_pos hp hp
    omega
  have prod : 3*(b*b) ≤ 128*((d-P)*(k*c-d)) := by
    rcases branch with ⟨eq,l,r⟩ | ⟨eq,l,r⟩
    · have step : 4*(d-P) ≤ b := by
        have a := Int.mul_le_mul_of_nonneg_left (show 8*(P-X) ≤ b by omega)
          (Int.le_of_lt hd)
        have t := Int.mul_le_mul_of_nonneg_right cap (Int.le_of_lt hb)
        rw [Int.mul_left_comm d 8,Int.mul_sub,Int.mul_comm d P] at a
        rw [Int.mul_assoc 2] at t
        apply Int.le_of_mul_le_mul_left _ hp
        rw [Int.mul_left_comm P 4,Int.mul_sub]
        omega
      exact margin_product b _ _ hb (by omega) (by omega)
    · have step : b ≤ 32*(P-d) := by
        have a := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt hd)
        have t := Int.mul_le_mul_of_nonneg_right half (Int.le_of_lt hb)
        rw [Int.mul_left_comm d 16,Int.mul_sub,Int.mul_comm d P] at a
        rw [Int.mul_assoc 2] at t
        apply Int.le_of_mul_le_mul_left _ hp
        rw [Int.mul_left_comm P 32,Int.mul_sub]
        omega
      rw [← Int.neg_mul_neg (d-P) (k*c-d)]
      exact margin_product b _ _ hb (by omega) (by omega)
  have := Int.mul_pos hc hd
  rw [Int.mul_assoc 2]
  omega

end Minc
