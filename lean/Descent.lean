import Pool
import Redistribution
import Local
namespace Minc
open Sampling
variable {n k q : Nat} {A : Matrix n} {rows : List (Fin n)}

def ImprovesMean (A : Matrix n) (k : Nat) (rows : List (Fin n)) :=
  let m := rows.length
  avgNum (pool A rows) (matrixTerms A rows) * (m*k)^m <
    per A * falling (m*k) m * m^m

theorem redistribution_descent (ha : Regular A k) (hk : 0 < k)
    (nd : rows.Nodup) (hm : 0 < rows.length) (drop : ImprovesMean A k rows) :
    ∃ B : Matrix n, Regular B k ∧ per B < per A ∧ changed A B ≤ rows.length := by
  have size := pool_length A rows ha
  obtain ⟨xs,hx,lower⟩ := shuffle_improvement (pool A rows) k rows.length (per A)
    (matrixTerms A rows) hm hk size (matrixTerms_valid A rows) (by rw [size]; exact drop)
  obtain ⟨hl,hc⟩ := shuffle_conservation _ _ hx
  obtain ⟨B,hb,hr,blocks,outside⟩ := redistribution ha nd (hl.trans size)
    (by intro j; rw [hc, pool_copies, total_to_sum])
  rw [← per_shuffle A B k rows xs nd outside blocks] at lower
  exact ⟨B,hb,lower,hr⟩

theorem LocalMinimum.no_mean_drop (h : LocalMinimum A k q) (hk : 0 < k)
    (nd : rows.Nodup) (hm : 0 < rows.length) (size : q * rows.length ≤ k) :
    ¬ ImprovesMean A k rows := by
  intro drop
  obtain ⟨B,hb,lt,le⟩ := redistribution_descent h.1 hk nd hm drop
  exact Nat.not_lt_of_ge (h.2 B hb (Nat.le_trans (Nat.mul_le_mul_left q le) size)) lt

def pooledMatrix (A : Matrix n) (rows : List (Fin n)) : Matrix n :=
  fun r j => if r ∈ rows then (rows.map fun t => A t j).sum else A r j

theorem mean_test (nd : rows.Nodup) :
    ImprovesMean A k rows ↔
      per (pooledMatrix A rows) * (rows.length*k)^rows.length <
      per A * falling (rows.length*k) rows.length * rows.length^rows.length := by
  rw [per_pooled A _ rows (pool A rows) nd
    (by intro r h j; simp [pooledMatrix,h])
    (by intro r h j; simp [pooledMatrix,h,pool_copies])]
  rfl
end Minc

namespace Minc
open Sampling
variable {n k : Nat} {A : Matrix n} {rows : List (Fin n)}

theorem exact_expectation (ha : Regular A k) (hk : 0 < k) (nd : rows.Nodup) :
    let words := shuffles (pool A rows)
    total words (fun xs => per (redistribute A k rows xs)) *
      falling (rows.length*k) rows.length =
    per (pooledMatrix A rows) * k^rows.length * words.length := by
  have h := permanent_expectation A (pooledMatrix A rows) (redistribute A k rows)
    k rows (pool A rows) hk (pool_length A rows ha) nd
    (by intro r hr j; simp [pooledMatrix,hr])
    (by intro r hr j; simp [pooledMatrix,hr,pool_copies])
    (fun xs _ => redistribute_outside A k rows xs)
    (fun xs _ => redistribute_blocks A k nd xs)
  rw [pool_length A rows ha] at h
  exact h

theorem strict_mean_iff (nd : rows.Nodup) (hm : 0 < rows.length) :
    ImprovesMean A k rows ↔
    per (pooledMatrix A rows) * k^rows.length <
      per A * falling (rows.length*k) rows.length := by
  rw [mean_test nd, Nat.mul_pow, Nat.mul_comm (rows.length^rows.length),
      ← Nat.mul_assoc, Nat.mul_lt_mul_right (Nat.pow_pos hm)]
end Minc
