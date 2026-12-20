import Std

namespace Minc

private theorem large_margin_product (r b x y : Int) (hb : 0 < b)
    (hr : 0 < r) (hx : r ≤ 2*x) (hy : b ≤ 2*y) : r*b ≤ 4*(x*y) := by
  have h := Int.mul_le_mul hx hy (by omega) (by omega)
  rw [show 2*x*(2*y) = 4*(x*y) by rw [show (4:Int) = 2*2 by rfl]; ac_rfl] at h
  exact h

/-- A witness at distance r from P suffices even when the support
deviation b is much larger than P. -/
theorem large_margin (P k b X d c r C : Int) (hp : 0 < P) (hk : 0 < k)
    (hb : 0 < b) (hX : 0 < X) (hd : 0 < d) (hc : 0 < c) (hr : 0 < r)
    (size : 100*r ≤ b) (width : 100*r ≤ P) (floor : 10^6*P^2 ≤ k*r^2)
    (branch : (k*c=P+b ∧ r ≤ -(X-P) ∧ -(X-P) ≤ 2*r) ∨
      (k*c=P-b ∧ r ≤ X-P ∧ X-P ≤ 2*r))
    (gap : 0 ≤ P^2-d*X) (sum : k*(2*P-d-X) ≤ 2*P) (cap : P ≤ C*r) :
    r*(P+b) ≤ 1000*C*((d-P)*(k*c-d)-2*c*d) := by
  simp only [show (10:Int)^6 = 1000000 by decide, Int.pow_succ, Int.pow_zero,
    Int.one_mul] at floor gap
  have kr : 1000000*P ≤ k*r := by
    apply Int.le_of_mul_le_mul_right _ hp
    rw [Int.mul_assoc 1000000,Int.mul_assoc k]
    exact Int.le_trans floor (Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul_of_nonneg_left (show r ≤ P by omega) (Int.le_of_lt hr))
      (Int.le_of_lt hk))
  have low : 100*(2*P-d-X) ≤ r := by
    apply Int.le_of_mul_le_mul_left _ hk
    rw [Int.mul_left_comm k 100]
    omega
  have half : P ≤ 2*d := by omega
  have upper : d ≤ 2*P := by
    apply Int.le_of_mul_le_mul_right _ hX
    have l := Int.mul_le_mul_of_nonneg_left (show P ≤ 2*X by omega) (Int.le_of_lt hp)
    rw [Int.mul_left_comm P 2] at l
    rw [Int.mul_assoc 2]
    omega
  have small : 1000*(c*d) ≤ r*b := by
    have big := Int.mul_le_mul_of_nonneg_right kr (Int.le_of_lt hb)
    have sq := Int.mul_le_mul_of_nonneg_left (show r ≤ b by omega) (Int.le_of_lt hr)
    have sk := Int.mul_le_mul_of_nonneg_left sq (Int.le_of_lt hk)
    have t := Int.mul_le_mul (show k*c ≤ P+b by omega) upper (Int.le_of_lt hd) (by omega)
    rw [Int.mul_assoc k,Int.add_mul,Int.mul_left_comm P 2,Int.mul_left_comm b 2,
      Int.mul_comm b P] at t
    rw [Int.mul_assoc 1000000,Int.mul_assoc k] at big
    apply Int.le_of_mul_le_mul_left _ hk
    rw [Int.mul_left_comm k 1000]
    have := Int.mul_pos hc hd
    have := Int.mul_pos hk this
    omega
  have prod : r*b ≤ 4*((d-P)*(k*c-d)) := by
    rcases branch with ⟨eq,l,h⟩ | ⟨eq,l,h⟩
    · have step : d-P ≤ 4*r := by
        have a := Int.mul_le_mul_of_nonneg_left (show P-X ≤ 2*r by omega)
          (Int.le_of_lt hd)
        have t := Int.mul_le_mul_of_nonneg_right upper (Int.le_of_lt hr)
        rw [Int.mul_left_comm d 2,Int.mul_sub,Int.mul_comm d P] at a
        rw [Int.mul_assoc 2] at t
        apply Int.le_of_mul_le_mul_left _ hp
        rw [Int.mul_left_comm P 4,Int.mul_sub]
        omega
      exact large_margin_product r b _ _ hb hr (by omega) (by omega)
    · have step : r ≤ 2*(P-d) := by
        have a := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt hd)
        have t := Int.mul_le_mul_of_nonneg_right half (Int.le_of_lt hr)
        rw [Int.mul_sub,Int.mul_comm d P] at a
        rw [Int.mul_assoc 2] at t
        apply Int.le_of_mul_le_mul_left _ hp
        rw [Int.mul_left_comm P 2,Int.mul_sub]
        omega
      rw [← Int.neg_mul_neg (d-P) (k*c-d)]
      exact large_margin_product r b _ _ hb hr (by omega) (by omega)
  have pos : 1 ≤ C := by
    apply Int.le_of_mul_le_mul_right _ hr
    rw [Int.one_mul]
    omega
  have cb := Int.mul_le_mul_of_nonneg_left (show r ≤ b by omega) (show 0 ≤ C by omega)
  have bc := Int.mul_le_mul_of_nonneg_right pos (Int.le_of_lt hb)
  rw [Int.one_mul] at bc
  have left := Int.mul_le_mul_of_nonneg_left (show P+b ≤ 2*(C*b) by omega) (Int.le_of_lt hr)
  have right : 2*(r*b) ≤ 1000*((d-P)*(k*c-d)-2*c*d) := by
    rw [Int.mul_assoc 2 c d]
    have := Int.mul_pos hc hd
    omega
  apply Int.le_trans left
  rw [Int.mul_left_comm r 2, Int.mul_left_comm r C, Int.mul_left_comm 2 C, Int.mul_assoc 1000,
    Int.mul_left_comm 1000 C]
  exact Int.mul_le_mul_of_nonneg_left right (by omega)

end Minc
