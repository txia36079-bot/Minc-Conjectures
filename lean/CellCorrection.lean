import Std

namespace Minc.Raw

private theorem cell_upper (P k d c U V a B g Z m : Int)
    (hp : 0 < P) (hk : 0 < k) (hd : 0 < d) (hc : 0 < c)
    (hu : 0 < U) (hv : 0 < V) (ha : 0 ≤ a) (hb : 0 ≤ B) (hg : 0 ≤ g) (hm : 0 ≤ m)
    (cap : k*c ≤ 2*P) (ratio : P ≤ 2*d) (mass : V ≤ 2*U*c)
    (entry : P*P*a ≤ 4*k*m*m) (hz : d*Z ≤ c*(B+g)) :
    P*(k*k*V*Z*a) ≤ 64*k*m*m*U*(B+g) := by
  have kn := Int.le_of_lt hk
  have cn := Int.le_of_lt hc
  have pn := Int.le_of_lt hp
  have un := Int.le_of_lt hu
  have bg := Int.add_nonneg hb hg
  have kk := Int.mul_nonneg kn kn
  have kc := Int.mul_nonneg kn cn
  have pp := Int.mul_nonneg pn pn
  have kc2 := Int.mul_le_mul cap cap kc (Int.mul_nonneg (by decide) pn)
  have rhs := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
    (Int.mul_nonneg kn hm) hm) un) bg
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hp hd)
  calc
    P*d*(P*(k*k*V*Z*a)) = (P*P*a)*(k*k*V)*(d*Z) := by ac_rfl
    _ ≤ (P*P*a)*(k*k*V)*(c*(B+g)) := Int.mul_le_mul_of_nonneg_left hz
      (Int.mul_nonneg (Int.mul_nonneg pp ha) (Int.mul_nonneg kk (Int.le_of_lt hv)))
    _ ≤ (4*k*m*m)*(k*k*(2*U*c))*(c*(B+g)) := by
      apply Int.mul_le_mul_of_nonneg_right _ (Int.mul_nonneg cn bg)
      exact Int.mul_le_mul entry (Int.mul_le_mul_of_nonneg_left mass kk)
        (Int.mul_nonneg kk (Int.le_of_lt hv))
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) kn) hm) hm)
    _ = (k*c*(k*c))*(8*(k*m*m*U*(B+g))) := by
      rw [show (8:Int) = 4*2 by decide]
      ac_rfl
    _ ≤ (2*P*(2*P))*(8*(k*m*m*U*(B+g))) :=
      Int.mul_le_mul_of_nonneg_right kc2 (Int.mul_nonneg (by decide) rhs)
    _ = P*(32*(k*m*m*U*(B+g))*P) := by
      rw [show (32:Int) = 2*2*8 by decide]
      ac_rfl
    _ ≤ P*(32*(k*m*m*U*(B+g))*(2*d)) := Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul_of_nonneg_left ratio (Int.mul_nonneg (by decide) rhs)) pn
    _ = P*d*(64*k*m*m*U*(B+g)) := by
      rw [show (64:Int) = 32*2 by decide]
      ac_rfl

/-- Bound the correction from a single column after clearing denominators. -/
theorem cell_correction (P k d c U V a h B g T Z m : Int)
    (hp : 0 < P) (hk : 0 < k) (hd : 0 < d) (hc : 0 < c)
    (hu : 0 < U) (hv : 0 < V) (ha : 0 ≤ a) (hb : 0 ≤ B) (hg : 0 ≤ g) (hm : 0 ≤ m)
    (cap : k*c ≤ 2*P) (ratio : P ≤ 2*d) (mass : V ≤ 2*U*c)
    (entry : P*P*a ≤ 4*k*m*m) (hh : -B ≤ h ∧ h ≤ B)
    (ht : -(c*g) ≤ T ∧ T ≤ c*g) (eq : d*Z = c*h-T) :
    -(64*k*m*m*U*(B+g)) ≤ P*(k*k*V*Z*a) ∧
    P*(k*k*V*Z*a) ≤ 64*k*m*m*U*(B+g) := by
  have lo := Int.mul_le_mul_of_nonneg_left hh.1 (Int.le_of_lt hc)
  have hi := Int.mul_le_mul_of_nonneg_left hh.2 (Int.le_of_lt hc)
  rw [Int.mul_neg] at lo
  have up := cell_upper P k d c U V a B g Z m hp hk hd hc hu hv ha hb hg hm
    cap ratio mass entry (by rw [Int.mul_add]; omega)
  have down := cell_upper P k d c U V a B g (-Z) m hp hk hd hc hu hv ha hb hg hm
    cap ratio mass entry (by rw [Int.mul_neg, Int.mul_add]; omega)
  rw [Int.mul_neg,Int.neg_mul,Int.mul_neg] at down
  exact ⟨by omega, up⟩

end Minc.Raw
