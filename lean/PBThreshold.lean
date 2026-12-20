import PBBase
import CentralChoose

namespace Minc.PB

def threshold (R : ℕ) : ℕ :=
  10^6 + 16000*(2*R+1)*(4^(2*(1+16*R)+2))^2

theorem threshold_large (R : ℕ) : 10^6 ≤ threshold R :=
  Nat.le_add_right _ _

theorem variance_budget (R : ℕ) (P d V x : ℝ) (hv : 0 ≤ V)
    (hx : (1-x)^2 ≤ 4*(d/P)^2) (hV : (d/P)^2*V ≤ 2*R) :
    1+2*(x-1)^2*V ≤ ((1+16*R : ℕ):ℝ) := by
  push_cast
  linarith [mul_le_mul_of_nonneg_right hx hv]

private theorem choose_compare (ℓ : ℕ) (f A : ℝ) (hf : 0 < f)
    (size : 16*A^2 < (ℓ:ℝ)*f^2) :
    4*((2*ℓ).choose ℓ:ℝ)*A < (2:ℝ)^(2*ℓ)*f := by
  let b : ℝ := (2*ℓ).choose ℓ
  have ch : ((ℓ:ℝ)+1)*b^2 ≤ (4:ℝ)^(2*ℓ) := by
    unfold b
    exact_mod_cast central_choose ℓ
  have bp : 0 < b := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have sq : (4*b*A)^2 < ((2:ℝ)^(2*ℓ)*f)^2 := by
    calc
      _ = 16*A^2*b^2 := by ring
      _ < (ℓ:ℝ)*f^2*b^2 := mul_lt_mul_of_pos_right size (pow_pos bp _)
      _ ≤ (4:ℝ)^(2*ℓ)*f^2 := by
        have ub := mul_le_mul_of_nonneg_right ch (sq_nonneg f)
        linarith [mul_nonneg (sq_nonneg b) (sq_nonneg f)]
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm (2*ℓ), pow_mul (2:ℝ) 2 (2*ℓ),show (2:ℝ)^2 = 4 by norm_num]
  change 4*b*A < _
  nlinarith [mul_pos (pow_pos (show (0:ℝ) < 2 by norm_num) (2*ℓ)) hf]

theorem threshold_bound (R ℓ : ℕ) (P d f A V : ℝ)
    (hp : 0 < P) (hd : 0 < d) (hf : 0 < f) (ha : 0 < A) (_hv : 0 ≤ V)
    (small : d*100 ≤ P) (hV : (d/P)^2*V ≤ 2*R)
    (peak : 1 ≤ 1000*(V+1)*f^2) (cap : A ≤ 4^(2*(1+16*R)+2))
    (size : (threshold R:ℝ)*P^2 ≤ (ℓ:ℝ)*d^2) :
    4*((2*ℓ).choose ℓ:ℝ)*A < (2:ℝ)^(2*ℓ)*f := by
  let C : ℝ := 4^(2*(1+16*R)+2)
  have eq : (threshold R:ℝ) = 10^6+16000*(2*(R:ℝ)+1)*C^2 := by
    unfold threshold C
    push_cast
    norm_num
  have low : (threshold R:ℝ) ≤ (ℓ:ℝ)*(d/P)^2 := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hp 2)]
    exact size
  have t := div_pos hd hp
  have t1 : d/P ≤ 1 := (div_le_one hp).mpr (by linarith)
  have up : (d/P)^2*(V+1) ≤ 2*R+1 := by nlinarith
  have s : 16000*(V+1)*A^2 < (ℓ:ℝ) := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (d/P))
    calc
      _ = 16000*((d/P)^2*(V+1))*A^2 := by ring
      _ ≤ 16000*(2*(R:ℝ)+1)*C^2 := by
        have h := mul_le_mul up (pow_le_pow_left₀ ha.le cap 2) (sq_nonneg A)
          (by linarith [Nat.cast_nonneg (α := ℝ) R])
        unfold C
        linarith
      _ < (threshold R:ℝ) := by rw [eq]; linarith
      _ ≤ _ := low
  apply choose_compare ℓ f A hf
  linarith [mul_lt_mul_of_pos_right s (pow_pos hf 2),
    mul_le_mul_of_nonneg_left peak (sq_nonneg A)]
end Minc.PB
