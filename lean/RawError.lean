import RawEnergy
import RawGram
import GContract

namespace Minc.Raw
open Average Kernel
variable {n : Nat} (A : Matrix n) (u s : Fin n)

private theorem expand_units (x : Fin n → Int) :
    (fun j => total (List.finRange n) (fun i => x i * unitZ i j)) = x := by
  funext j
  have sym (i : Fin n) : unitZ i j = unitZ j i := by
    simp only [unitZ,unitN,show j = i ↔ i = j from eq_comm]
  simpa only [total, sym, Int.mul_comm] using
    unit_pick j (List.finRange n) x (range_nd n) (Laplace.member j)

theorem M_expand (x y : Fin n → Int) :
    total (List.finRange n) (fun i => x i * M A u s (unitZ i) y) = M A u s x y := by
  unfold M
  rw [← Schur.M_sum (background A u s) (row A s) (List.finRange n) x unitZ y,
    expand_units]

private theorem minus_total (l : List (Fin n)) (f g : Fin n → Int) :
    total l (fun i => f i - g i) = total l f - total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

private theorem scalar_total (l : List (Fin n)) (a : Int) (f : Fin n → Int) :
    total l (fun i => a * f i) = a * total l f := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at *
    rw [ih]

theorem M_gram (x y : Fin n → Int) :
    total (List.finRange n) (fun i => x i * M A u s (col A i) y) = M A u s (gram A x) y := by
  unfold M
  rw [← Schur.M_sum (background A u s) (row A s) (List.finRange n) x (col A) y,
    ← funext (gram_col A x)]

/-- Sum the coordinate residuals against an arbitrary integer vector. -/
theorem error_eq (k : Nat) (x y : Fin n → Int) :
    error A u s k x y =
      (k:Int)^2 * M A u s x y - M A u s (gram A x) y - (per A:Int)^2 * dot x y := by
  simp only [error, dot, residual, Int.mul_sub, Int.mul_left_comm _ ((k:Int)^2),
    Int.mul_left_comm _ ((per A:Int)^2), minus_total, scalar_total, M_expand, M_gram]

end Minc.Raw
