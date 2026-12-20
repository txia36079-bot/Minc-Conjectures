import Std

namespace Minc

/-- An upper bound for the gap at integer scale. The two error terms
come from the square of the deviation and the linear perturbation. -/
theorem energy_scale (P d e r k t H G : Int)
    (hp : 0 < P) (hd : 0 < d) (hk : 0 < k) (he : 0 ≤ e) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (tk : t ≤ k) (band : -r ≤ d-P ∧ d-P ≤ r)
    (gap : G = (d-P)*(d-P)+d*H)
    (upper : k^2*H ≤ (2*P+200000*e)*t) (cap : d ≤ 2*P) :
    k^2*G ≤ 2*P*P*t + k*k*r*r + (2*r+400000*e)*P*k := by
  have sq : (d-P)*(d-P) ≤ r*r := by
    by_cases h : 0 ≤ d-P
    · exact Int.mul_self_le_mul_self h band.2
    have h' := Int.mul_self_le_mul_self (show 0 ≤ -(d-P) by omega) (show -(d-P) ≤ r by omega)
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using h'
  have sq' := Int.mul_le_mul_of_nonneg_left sq (Int.le_of_lt (Int.mul_pos hk hk))
  have main := Int.mul_le_mul_of_nonneg_left upper (Int.le_of_lt hd)
  have dev := Int.mul_le_mul_of_nonneg_right (show d ≤ P+r by omega)
    (Int.mul_nonneg (show 0 ≤ 2*P by omega) ht)
  have err := Int.mul_le_mul_of_nonneg_right cap
    (Int.mul_nonneg (show 0 ≤ 200000*e by omega) ht)
  have tail := Int.mul_le_mul_of_nonneg_left tk
    (Int.mul_nonneg (show 0 ≤ 2*r+400000*e by omega) (Int.le_of_lt hp))
  rw [gap]
  rw [show 400000 = (200000:Int)*2 by decide] at tail ⊢
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one, Int.mul_add, Int.add_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at sq' main dev err tail ⊢
  omega

end Minc
