import RawIdentity
import RawGram

namespace Minc.Raw
open Kernel
variable {n : Nat} (A : Matrix n) (u s : Fin n)

def test (i a : Fin n) := Schur.diff 1 1 (unitZ i) (unitZ a)

/-- A two-coordinate test extracts a difference of Gram columns. -/
theorem gram_test (i a j : Fin n) :
    gram A (test i a) j = col A i j - col A a j := by
  rw [gram_col]
  let f := fun l => col A l j
  have h := Hessian.sum_lin_int (List.finRange n) 1 1
    (fun l => unitZ i l * f l) (fun l => unitZ a l * f l)
  rw [unit_pick i _ f (range_nd n) (Laplace.member i),
      unit_pick a _ f (range_nd n) (Laplace.member a)] at h
  simpa only [test,Schur.diff,Int.one_mul,Int.sub_mul,Average.total,f] using h

theorem M_unit_diff (i : Fin n) (hus : u ≠ s) :
    M A u s (unitZ i) (rowDiff A u s) = tiltNum A u s i := by
  have eq : rowDiff A u s = Schur.diff 1 1 (row A u) (row A s) := by
    funext j
    simp [rowDiff,Schur.diff,row]
  unfold M
  rw [eq,Schur.M_symm,Schur.M_lin,Schur.M_symm _ _ (row A u),Schur.M_symm _ _ (row A s),
    Schur.kernel,schur_tilt A u s i hus,Int.one_mul,Int.one_mul,Int.sub_zero]

/-- Subtract two residual equations at the row difference. -/
theorem residual_diff (k : Nat) (i a : Fin n) (hus : u ≠ s) :
    let z := rowDiff A u s
    residual A u s k i z - residual A u s k a z =
      (k:Int)^2 * (tiltNum A u s i - tiltNum A u s a) -
      M A u s (gram A (test i a)) z - (per A:Int)^2 * (z i - z a) := by
  have eq : gram A (test i a) = Schur.diff 1 1 (col A i) (col A a) := by
    funext j
    simp only [gram_test,Schur.diff,Int.one_mul]
  dsimp only [residual]
  rw [M_unit_diff A u s i hus,M_unit_diff A u s a hus,eq]
  unfold M
  rw [Schur.M_lin,Int.one_mul,Int.one_mul,Int.mul_sub,Int.mul_sub]
  omega

end Minc.Raw
