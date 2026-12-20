import RawDifference
import RawPSD
import SchurTriangle

namespace Minc.Raw
open Kernel
variable {n k q : Nat} (A : Matrix n) (u s : Fin n)

/-- Bound the Schur energy of a two-column test by its separate column energies. -/
theorem test_triangle (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (hus : u ≠ s) (i a : Fin n) :
    M A u s (gram A (test i a)) (gram A (test i a)) ≤
    2*(M A u s (col A i) (col A i) + M A u s (col A a) (col A a)) := by
  have eq : gram A (test i a) = Schur.diff 1 1 (col A i) (col A a) := by
    funext j
    simp only [gram_test, Schur.diff, Int.one_mul]
  rw [eq]
  simpa only [M, Int.one_mul] using Schur.triangle (background A u s) (row A s)
    (M_psd A u s hm hk budget hus) 1 1 (col A i) (col A a)

end Minc.Raw
