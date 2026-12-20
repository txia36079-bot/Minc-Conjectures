import Std

namespace Minc

/-- The two-sided coordinate estimate forces positive mass and controls
the error after subtracting its leading term. -/
theorem mass_ratio (P d c D W U m : Int) (hp : 0 < P) (hd : 0 < d)
    (hc : 0 < c) (hD : 0 < D) (hW : 0 < W) (hm : 0 ≤ m) (width : 1000*m ≤ P)
    (est : (P-20*m)*(U*c) ≤ P*(d*D*W) ∧ P*(d*D*W) ≤ (P+20*m)*(U*c)) :
    0 < U ∧ d*D*W ≤ 2*U*c ∧
      -(20*m*(U*c)) ≤ P*(d*D*W-U*c) ∧ P*(d*D*W-U*c) ≤ 20*m*(U*c) := by
  obtain ⟨lo,hi⟩ := est
  have pos := Int.mul_pos hp (Int.mul_pos (Int.mul_pos hd hD) hW)
  have hu : 0 < U := by
    apply Int.lt_of_not_ge
    intro h
    have neg := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hc)
    rw [Int.zero_mul] at neg
    have e := Int.mul_le_mul_of_nonneg_left neg (show 0 ≤ P+20*m by omega)
    rw [Int.mul_zero] at e
    omega
  have cmp := Int.mul_le_mul_of_nonneg_right (show P+20*m ≤ P*2 by omega)
    (Int.le_of_lt (Int.mul_pos hu hc))
  rw [Int.mul_assoc P 2,← Int.mul_assoc 2] at cmp
  refine ⟨hu,Int.le_of_mul_le_mul_left (Int.le_trans hi cmp) hp,?_⟩
  rw [Int.sub_mul] at lo
  rw [Int.add_mul] at hi
  rw [Int.mul_sub P]
  omega

end Minc
