import Schur

namespace Minc.Schur
variable {ι : Type}

/-- Shift the direction into the orthogonal complement of t.
The factor K(t,t) clears the denominator in the projection. -/
theorem shift_identity (K : Form ι) (t x : Vec ι) :
    let z := diff (K.K t t) (K.K t x) x t
    K.K t z = 0 ∧ -K.K z z = K.K t t * M K t x x := by
  intro z
  have orth : K.K t z = 0 := by
    rw [K.symm]
    unfold z
    rw [K.lin,K.symm x t,Int.mul_comm,Int.sub_self]
  refine ⟨orth,?_⟩
  have step : K.K z z = K.K t t * K.K x z - K.K t x * K.K t z :=
    K.lin _ _ _ _ _
  rw [step,orth,Int.mul_zero,Int.sub_zero,K.symm x z]
  unfold z M
  rw [K.lin,Int.mul_sub,Int.mul_sub]
  omega

/-- The shift only uses the values of the comparison kernel H on its
diagonal, so H can also be a partially evaluated trilinear form. -/
theorem shift_bound (K : Form ι) (H : Vec ι → Vec ι → Int) (t : Vec ι)
    (hg : 0 < K.K t t)
    (hyp : ∀ z, K.K t z = 0 → H t t * (-K.K z z) ≤ -(3 * K.K t t * H z z))
    (x : Vec ι) :
    let z := diff (K.K t t) (K.K t x) x t
    H t t * M K t x x ≤ -(3 * H z z) := by
  intro z
  have e := shift_identity K t x
  have h := hyp z e.1
  rw [e.2,Int.mul_left_comm,Int.mul_comm 3,Int.mul_assoc (K.K t t) 3,
    ← Int.mul_neg] at h
  exact Int.le_of_mul_le_mul_left h hg

/-- Equation (9), with the mixed-direction estimate (8) as input. -/
theorem direction_shift (K H : Form ι) (t : Vec ι)
    (_ha : 0 < H.K t t) (hg : 0 < K.K t t)
    (hyp : ∀ z, K.K t z = 0 → H.K t t * (-K.K z z) ≤ -(3 * K.K t t * H.K z z))
    (x : Vec ι) :
    let z := diff (K.K t t) (K.K t x) x t
    H.K t t * M K t x x ≤ -(3 * H.K z z) :=
  shift_bound K H.K t hg hyp x

end Minc.Schur

namespace Minc.Schur
variable {ι : Type}

/-- Completing the square after (9), for any numerator g and shift b. -/
theorem shifted_square (H : Form ι) (t x : Vec ι) (g b : Int) :
    let z := diff g b x t
    H.K t t * (-H.K z z) ≤ (g*g) * M H t x x := by
  intro z
  let D := g * H.K t x - b * H.K t t
  have sq : 0 ≤ D*D := by
    by_cases h : 0 ≤ D
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -D := by omega
      simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg h' h'
  have eq : H.K t t * (-H.K z z) + D*D = (g*g) * M H t x x := by
    have ex : H.K z z = g * H.K x z - b * H.K t z := H.lin _ _ _ _ _
    rw [ex,H.symm x z,H.symm t z]
    unfold D z M
    rw [H.lin,H.lin,H.symm x t]
    simp only [Int.mul_neg,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  omega

end Minc.Schur
