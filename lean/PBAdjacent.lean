import PBRepresentation
import Mathlib.Tactic.FieldSimp

namespace Minc.PB

theorem adjacent {ℓ : ℕ} {F : ℕ → ℕ} {x Z : ℝ} {ps : List ℝ}
    (hl : 0 < ℓ) (hf : 0 < F ℓ) (hm : 0 < F (ℓ-1)) (hx : 0 < x) (hz : 0 < Z)
    (coeff : ∀ j : ℕ, ((2*ℓ).choose j:ℝ)*F j = Z*x^j*law ps j)
    (ratio : x = ((2*ℓ).choose (ℓ+1):ℝ)*F (ℓ+1) / (((2*ℓ).choose ℓ:ℝ)*F ℓ)) :
    0 < law ps ((ℓ:ℤ)-1) ∧ 0 < law ps ℓ ∧ law ps ((ℓ:ℤ)+1) = law ps ℓ ∧
    law ps ((ℓ:ℤ)-1)/law ps ℓ =
      (((2*ℓ).choose (ℓ-1):ℝ)*F (ℓ-1)*x)/(((2*ℓ).choose ℓ:ℝ)*F ℓ) := by
  have pos (j : ℕ) (hj : j ≤ 2*ℓ) (fj : 0 < F j) : 0 < law ps j := by
    have p : 0 < ((2*ℓ).choose j:ℝ)*F j :=
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) (Nat.cast_pos.mpr fj)
    rw [coeff] at p
    exact pos_of_mul_pos_right p (mul_pos hz (pow_pos hx j)).le
  have p := pos ℓ (by omega) hf
  have m := pos (ℓ-1) (by omega) hm
  have cast : ((ℓ-1 : ℕ):ℤ) = (ℓ:ℤ)-1 := by omega
  rw [← cast]
  refine ⟨m,p,?_,?_⟩
  · rw [coeff,coeff] at ratio
    have e := (eq_div_iff (mul_pos (mul_pos hz (pow_pos hx ℓ)) p).ne').mp ratio
    rw [Nat.cast_add,Nat.cast_one,pow_succ] at e
    apply mul_left_cancel₀ (mul_pos (mul_pos hz (pow_pos hx ℓ)) hx).ne'
    calc
      _ = x*(Z*x^ℓ*law ps ℓ) := by rw [e]; ring
      _ = _ := by ring
  · rw [coeff,coeff]
    have eq : x^(ℓ-1)*x = x^ℓ := by rw [← pow_succ,Nat.sub_add_cancel hl]
    rw [show Z*x^(ℓ-1)*law ps ((ℓ-1 : ℕ):ℤ)*x =
      Z*x^ℓ*law ps ((ℓ-1 : ℕ):ℤ) by
        rw [mul_right_comm, mul_assoc Z,eq]]
    exact (mul_div_mul_left _ _ (mul_pos hz (pow_pos hx ℓ)).ne').symm

end Minc.PB
