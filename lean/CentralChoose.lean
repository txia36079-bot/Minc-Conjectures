import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Minc.PB

theorem central_ratio (n : ℕ) :
    (n+1)*(2*n).choose (n+1) = n*(2*n).choose n := by
  rw [mul_comm, Nat.choose_succ_right_eq, show 2*n-n = n by omega, mul_comm]

theorem central_symm (n : ℕ) (hn : 0 < n) :
    (2*n).choose (n-1) = (2*n).choose (n+1) :=
  Nat.choose_symm_of_eq_add (by omega)

theorem central_step (n : ℕ) :
    (n+1)*(2*(n+1)).choose (n+1) = 2*(2*n+1)*(2*n).choose n := by
  rw [show 2*(n+1)=2*n+1+1 by omega,Nat.choose_succ_succ,Nat.choose_symm_half,
    Nat.mul_add,mul_comm (n+1),← show 2*n+1-n=n+1 by omega,
    ← Nat.choose_mul_succ_eq]
  ring

theorem central_choose (n : ℕ) : (n+1)*((2*n).choose n)^2 ≤ 4^(2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : 0 < (n+1)^2 := Nat.pow_pos (by omega)
    have est : (n+1+1)*(2*(2*n+1))^2 ≤ 16*(n+1)^2*(n+1) := by
      nlinarith
    apply Nat.le_of_mul_le_mul_left _ p
    calc
      _ = (n+1+1)*((n+1)*(2*(n+1)).choose (n+1))^2 := by ring
      _ = (n+1+1)*(2*(2*n+1))^2*((2*n).choose n)^2 := by rw [central_step]; ring
      _ ≤ 16*(n+1)^2*(n+1)*((2*n).choose n)^2 := Nat.mul_le_mul_right _ est
      _ ≤ 16*(n+1)^2*4^(2*n) := by rw [mul_assoc (16*(n+1)^2)]; exact Nat.mul_le_mul_left _ ih
      _ = _ := by rw [show 2*(n+1) = 2*n+2 by omega,pow_add]; ring

end Minc.PB
