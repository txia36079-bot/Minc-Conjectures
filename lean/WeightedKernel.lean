import ColumnKernelSum
import FourNorm
import Average

namespace Minc.Kernel
variable {n : Nat} (A : Matrix n) (u s i : Fin n)

theorem h_unit (z : Fin n → Int) :
    H A u s (unitZ i) z = ((List.finRange n).map fun j => z j * second A u s j i).sum := by
  have e : H A u s (unitZ i) z = H A u s z (unitZ i) := Hessian.form_symm A _ _ _ _
  rw [e, h_entries]
  congr 2
  funext j
  have h := unit_pick i (List.finRange n) (fun l => z j * second A u s j l)
    (range_nd n) (Laplace.member i)
  simpa only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm] using h

private theorem pull_scale (l : List (Fin n)) (D : Int) (f : Fin n → Int) :
    (l.map fun j => D * f j).sum = D * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons j l ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

/-- On the column-orthogonal hyperplane the rank-one part drops out,
and the common denominator replaces every supported factor bₜ gₜ. -/
theorem weighted_kernel (b : Fin n → Int) (D : Int)
    (hb : ∀ t ∈ rest u s, 0 < A t i → b t * gNum A u s t i = D)
    (x z : Fin n → Int) (hz : H A u s (unitZ i) z = 0) :
    Average.total (rest u s) (fun t => (A t i : Int) * b t * schur A u s t i x z) =
      D * (z i * H A u s (unitZ i) x - H A u s x z) := by
  have step (t) (ht : t ∈ rest u s) :
      (A t i : Int) * b t * schur A u s t i x z =
      (-D) * ((A t i : Int) * bilinear A u s t i x z) := by
    by_cases zero : A t i = 0
    · simp [zero]
    have ht' : t ≠ u ∧ t ≠ s := by simpa [rest, Laplace.member] using ht
    have v : bilinear A u s t i (row A t) z = 0 := by
      rw [symm, bilinear_contract A u s t i ht'.1 ht'.2, ← h_unit, hz]
    change (A t i : Int) * b t * (bilinear A u s t i (row A t) x *
      bilinear A u s t i (row A t) z - gNum A u s t i * bilinear A u s t i x z) = _
    rw [v, Int.mul_zero, Int.zero_sub, Int.mul_neg, Int.neg_mul, ← hb t ht (Nat.pos_of_ne_zero zero)]
    congr 1
    ac_rfl
  unfold Average.total
  rw [List.map_congr_left step, pull_scale, column_kernel_sum, hz, Int.mul_zero,
    Int.sub_zero, Int.neg_mul, ← Int.mul_neg, Int.neg_sub]

end Minc.Kernel
