import Descent

namespace Minc
open Sampling

private theorem bernoulli_falling (m k i : Nat) (size : 2*m ≤ k) (h : i ≤ m) :
    (k-i)*(m*k)^i ≤ k*falling (m*k) i := by
  induction i with
  | zero => simp [falling]
  | succ i ih =>
    have loss : (k-i)*i ≤ m*k := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
    have step : (k-(i+1))*(m*k) ≤ (k-i)*(m*k-i) := by
      rw [Nat.mul_sub,show k-i = k-(i+1)+1 by omega,Nat.add_mul,Nat.one_mul]
      rw [show k-i = k-(i+1)+1 by omega] at loss
      omega
    rw [falling_split,show falling (m*k-i) 1 = m*k-i by simp [falling],
      ← Nat.mul_assoc k, Nat.pow_succ, Nat.mul_comm ((m*k)^i), ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ step)
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (ih (by omega))

theorem falling_half (m k : Nat) (_hm : 0 < m) (hk : 0 < k) (size : 2*m ≤ k) :
    (m*k)^m ≤ 2*falling (m*k) m := by
  have b := bernoulli_falling m k m size (Nat.le_refl _)
  apply Nat.le_of_mul_le_mul_left _ hk
  have a := Nat.mul_le_mul_right ((m*k)^m) (show k ≤ 2*(k-m) by omega)
  rw [Nat.mul_assoc 2] at a
  rw [Nat.mul_left_comm k 2]
  exact Nat.le_trans a (Nat.mul_le_mul_left _ b)

theorem improves_mean_half {n k : Nat} {A : Matrix n} {rows : List (Fin n)}
    (nd : rows.Nodup) (hm : 0 < rows.length) (hk : 0 < k) (size : 2*rows.length ≤ k)
    (drop : 2*per (pooledMatrix A rows) < per A*rows.length^rows.length) :
    ImprovesMean A k rows := by
  rw [mean_test nd]
  have p := falling_pos (show rows.length ≤ rows.length*k by
    simpa using Nat.mul_le_mul_left rows.length (show 1 ≤ k by omega))
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (falling_half _ _ hm hk size))
  rw [Nat.mul_left_comm _ 2, ← Nat.mul_assoc, Nat.mul_right_comm (per A)]
  exact Nat.mul_lt_mul_of_pos_right drop p

end Minc
