import Leading

namespace Minc
namespace SquareLimit
open Hessian

/-- The integer part of a square root, computed by advancing one unit
in the argument at a time. Only its bounding inequalities are needed. -/
private def floorRoot : Nat → Int
  | 0 => 0
  | n+1 =>
    let x := floorRoot n
    if (x + 1) * (x + 1) ≤ (n : Int) + 1 then x + 1 else x

private theorem floor_spec (n : Nat) :
    0 ≤ floorRoot n ∧ floorRoot n * floorRoot n ≤ (n : Int) ∧
    (n : Int) < (floorRoot n + 1) * (floorRoot n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [floorRoot, Int.natCast_succ]
    split
    · simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] at *
      omega
    · omega

def approx (w : Int) (N : Nat) := floorRoot (((N : Int)^2 * w).toNat)

private theorem approx_bound (w : Int) (hw : 0 ≤ w) (N : Nat) (hn : 1 ≤ N) :
    mag (approx w N * approx w N - (N : Int)^2 * w) ≤
      (w + w + 3) * (N : Int) := by
  let x := approx w N
  have hs : 0 ≤ (N : Int)^2 * w :=
    Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by omega : (0 : Int) < N))) hw
  have h := floor_spec (((N : Int)^2 * w).toNat)
  rw [Int.toNat_of_nonneg hs] at h
  change 0 ≤ x ∧ x*x ≤ (N : Int)^2*w ∧ (N : Int)^2*w < (x+1)*(x+1) at h
  have large : w ≤ (w+1)*(w+1) := by
    have := Int.mul_nonneg hw hw
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have upper : x*x ≤ ((w+1)*N)*((w+1)*N) := by
    apply Int.le_trans h.2.1
    have l := Int.mul_le_mul_of_nonneg_left large
      (show 0 ≤ (N : Int)^2 from Int.le_of_lt (Int.pow_pos (by omega : (0 : Int) < N)))
    simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_assoc,Int.mul_comm,
      Int.mul_left_comm] using l
  have xle : x ≤ (w+1)*N := by
    apply Int.le_of_not_gt
    intro bad
    have nn := Int.mul_nonneg (show 0 ≤ w+1 by omega) (Int.ofNat_nonneg N)
    have lo := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt bad) nn
    have hi := Int.mul_lt_mul_of_pos_right bad (by omega : 0 < x)
    omega
  change mag (x*x - (N : Int)^2*w) ≤ _
  unfold mag
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] at h xle ⊢
  omega

theorem approx_leading (w : Int) (hw : 0 ≤ w) :
    Leading 2 (fun N => approx w N * approx w N) w := by
  refine ⟨w+w+3, by omega, ?_⟩
  intro N hn
  have h := Int.mul_le_mul_of_nonneg_right (approx_bound w hw N hn) (Int.ofNat_nonneg N)
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_assoc] using h

theorem exact_leading (v : Int) :
    Leading 2 (fun N => (v * N) * (v * N)) (v*v) := by
  refine ⟨0, by decide, ?_⟩
  intro N _
  have h : v * N * (v * N) = (N : Int)^2 * (v*v) := by
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl
  simp only [h]
  simp [mag]

theorem leading_nonnegative {d : Nat} {f : Nat → Int} {a : Int} (h : Leading d f a)
    (hn : ∀ N : Nat, 1 ≤ N → 0 ≤ f N) : 0 ≤ a := by
  apply Int.le_of_not_gt
  intro bad
  have neg := (Leading.const (-1)).mul h
  obtain ⟨K,hK⟩ := neg.positive (by simp; omega)
  have hneg := hK (K+1) (by omega)
  simp only [Int.neg_mul,Int.one_mul] at hneg
  have := hn (K+1) (by omega)
  omega
end SquareLimit

open SquareLimit Hessian in
/-- Nonnegativity on squares of rationals extends to all nonnegative
rationals. We evaluate at p = floor(N sqrt(uv)), q = Nv, and extract
the degree-four coefficient by an explicit integer error estimate. -/
theorem rational_square_test (a b c : Int)
    (h : ∀ p q : Int, 0 < q → 0 ≤ a*p^4 + b*p^2*q^2 + c*q^4)
    (u v : Int) (hu : 0 ≤ u) (hv : 0 < v) :
    0 ≤ a*u^2 + b*u*v + c*v^2 := by
  have P := approx_leading (u*v) (Int.mul_nonneg hu (Int.le_of_lt hv))
  have Q := exact_leading v
  have L := ((((Leading.const a).mul P).mul P).add (((Leading.const b).mul P).mul Q)).add
    (((Leading.const c).mul Q).mul Q)
  have result := leading_nonnegative L (by
    intro N hn
    have t := h (approx (u*v) N) (v*N) (Int.mul_pos hv (by omega))
    simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc] using t)
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hv hv)
  rw [Int.mul_zero]
  simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one, Int.mul_add, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm] using result
end Minc
