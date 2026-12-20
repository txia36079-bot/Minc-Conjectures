import RawPSD
import BackgroundEntries

namespace Minc.Raw
open Kernel
variable {n k q : Nat} (A : Matrix n) (u s : Fin n)

private theorem coordinate_root (x b : Int) (hb : 0 ≤ b) (hs : x*x ≤ b*b) : x ≤ b := by
  apply Int.le_of_not_gt
  intro bad
  have h₁ := Int.mul_lt_mul_of_pos_left bad (Int.lt_of_le_of_lt hb bad)
  have h₂ := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt bad) hb
  omega

/-- Coordinate control in the background Schur form and the corresponding
exact identity in the complementary-minor form. -/
theorem coordinate_test (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (hus : u ≠ s) (i : Fin n) (y : Fin n → Int) (g : Int)
    (hg : 0 ≤ g) (hy : M A u s y y ≤ g*g) :
    let c := (minor A [u] [i] : Int)
    let T := M A u s (unitZ i) y
    (-(c*g) ≤ T ∧ T ≤ c*g) ∧
      (overlapNum A u s:Int)*H A u s (unitZ i) y = c*H A u s (row A s) y-T := by
  intro c T
  have is' : (background A u s).K (row A s) (unitZ i) = c :=
    ((background A u s).symm _ _).trans (background_is A u s i hus)
  have ss : (background A u s).K (row A s) (row A s) = (overlapNum A u s:Int) :=
    background_ss A u s hus
  have ii : (background A u s).K (unitZ i) (unitZ i) = 0 := by
    rw [background_eval, background_ij A u s i i hus]
    simp [second]
  constructor
  · have diag : M A u s (unitZ i) (unitZ i) = c*c := by
      simp only [M, Schur.M, is', ii, Int.mul_zero, Int.sub_zero]
    have h := M_cauchy A u s hm hk budget hus (unitZ i) y
    rw [diag] at h
    have hc : 0 ≤ c := Int.ofNat_nonneg _
    have sq : T*T ≤ c*g*(c*g) := by
      rw [show c*g*(c*g) = c*c*(g*g) by ac_rfl]
      exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left hy (Int.mul_nonneg hc hc))
    have pos := Int.mul_nonneg hc hg
    have neg := coordinate_root (-T) _ pos (by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]; exact sq)
    exact ⟨by omega, coordinate_root _ _ pos sq⟩
  · unfold T M Schur.M
    rw [is', ss, background_eval, background_eval]
    omega

end Minc.Raw
