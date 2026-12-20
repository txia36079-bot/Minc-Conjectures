import Std
namespace Minc

/-- A scale R with 220 m R ≤ P absorbs the band constant 48000. -/
theorem scale_band (P m h W : Int) (pP : 0 < P) (pm : 0 ≤ m) (ph : 0 ≤ h)
    (_pW : 0 ≤ W) (hw : P*P*W ≤ 48000*m*m*h*h) (small : 1000*m ≤ P) :
    16*W ≤ h*h ∧ ∀ R : Int, 0 ≤ R → 220*m*R ≤ P → R*R*W ≤ h*h := by
  have all (R : Int) (pR : 0 ≤ R) (hr : 220*m*R ≤ P) : R*R*W ≤ h*h := by
    have u := Int.mul_nonneg (Int.mul_nonneg (show (0:Int) ≤ 220 by decide) pm) pR
    have sq := Int.mul_le_mul hr hr u (Int.le_of_lt pP)
    have h2 := Int.mul_nonneg ph ph
    have r2 := Int.mul_nonneg pR pR
    have t := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg pm pm) r2) h2
    apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pP pP)
    calc
      _ = R*R*(P*P*W) := by ac_rfl
      _ ≤ R*R*(48000*m*m*h*h) := Int.mul_le_mul_of_nonneg_left hw r2
      _ = 48000*(m*m*(R*R)*(h*h)) := by ac_rfl
      _ ≤ 48400*(m*m*(R*R)*(h*h)) := by omega
      _ = (220*m*R)*(220*m*R)*(h*h) := by
        rw [show (48400 : Int) = 220*220 from rfl]
        ac_rfl
      _ ≤ _ := Int.mul_le_mul_of_nonneg_right sq h2
  refine ⟨?_, all⟩
  rw [show (16 : Int) = 4*4 from rfl]
  exact all 4 (by decide) (by rw [Int.mul_comm _ 4]; omega)

end Minc
