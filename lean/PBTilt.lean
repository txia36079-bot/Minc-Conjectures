import PBBase
import CentralChoose
import Mathlib.Tactic.FieldSimp

namespace Minc.PB

theorem tilt (R ℓ : ℕ) (P d X Y : ℝ) (hr : 0 < R) (hl : 0 < ℓ)
    (hp : 0 < P) (hd : 0 < d) (hx : 0 < X) (hy : 0 < Y)
    (width : 100*d ≤ P) (bx : |X-P| ≤ d) (_by : |Y-P| ≤ d)
    (gap : d^2 ≤ (R:ℝ)*(P^2-X*Y)) (floor : P^2 ≤ (ℓ:ℝ)*d^2) :
    let x := ((2*ℓ).choose (ℓ+1):ℝ)*X / (((2*ℓ).choose ℓ:ℝ)*P)
    1/2 ≤ x ∧ x ≤ 2 ∧ (1-x)^2 ≤ 4*(d/P)^2 ∧
      (d/P)^2 ≤ (R:ℝ)*(1-(((2*ℓ).choose (ℓ-1):ℝ)*Y*x)/(((2*ℓ).choose ℓ:ℝ)*P)) := by
  intro x
  let a := ((2*ℓ).choose ℓ:ℝ)
  let b := ((2*ℓ).choose (ℓ+1):ℝ)
  have pa : 0 < a := by unfold a; exact_mod_cast Nat.choose_pos (show ℓ ≤ 2*ℓ by omega)
  have pb : 0 < b := by unfold b; exact_mod_cast Nat.choose_pos (show ℓ+1 ≤ 2*ℓ by omega)
  have pl : (0:ℝ) < ℓ := by exact_mod_cast hl
  have pr : (0:ℝ) < R := by exact_mod_cast hr
  have rel : ((ℓ:ℝ)+1)*b = ℓ*a := by unfold a b; exact_mod_cast central_ratio ℓ
  have ba : b ≤ a := le_of_mul_le_mul_left (a:=(ℓ:ℝ)) (by nlinarith [rel]) pl
  have eq : x*(a*P) = b*X := div_mul_cancel₀ _ (ne_of_gt (mul_pos pa hp))
  have px : 0 < x := div_pos (mul_pos pb hx) (mul_pos pa hp)
  have eq' : ((ℓ:ℝ)+1)*(x*P) = ℓ*X := by
    apply mul_left_cancel₀ pa.ne'
    linarith only [congrArg (fun y => ((ℓ:ℝ)+1)*y) eq,congrArg (fun y => y*X) rel]
  obtain ⟨lo,hi⟩ := abs_le.mp bx
  have cap : P ≤ (ℓ:ℝ)*d := by
    apply le_of_mul_le_mul_right _ hd
    nlinarith [mul_le_mul_of_nonneg_right (show d ≤ P by linarith) hp.le]
  have lower : P-2*d ≤ x*P := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<ℓ+1 by linarith)
    nlinarith [mul_le_mul_of_nonneg_left lo pl.le]
  have upper : x*P ≤ X := by
    apply le_of_mul_le_mul_left _ pl
    nlinarith [mul_pos px hp]
  refine ⟨(le_of_mul_le_mul_right (by linarith : 1/2*P ≤ x*P) hp),
    le_of_mul_le_mul_right (by linarith : x*P ≤ 2*P) hp, ?_, ?_⟩
  · rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hp 2),← mul_pow]
    nlinarith [mul_nonneg (show 0 ≤ 2*d-(1-x)*P by linarith)
      (show 0 ≤ 2*d+(1-x)*P by linarith)]
  · rw [central_symm ℓ hl,div_pow,div_le_iff₀ (pow_pos hp 2),mul_assoc,sub_mul,one_mul]
    apply le_trans gap
    apply mul_le_mul_of_nonneg_left _ pr.le
    apply sub_le_sub_left
    change b*Y*x/(a*P)*P^2 ≤ X*Y
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos pa hp)]
    calc
      _ = b*(x*P)*(Y*P) := by ring
      _ ≤ a*X*(Y*P) := mul_le_mul_of_nonneg_right
        (mul_le_mul ba upper (mul_pos px hp).le pa.le) (mul_pos hy hp).le
      _ = _ := by ring

end Minc.PB
