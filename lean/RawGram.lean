import RawEnergy

namespace Minc.Raw
open Average Kernel
variable {n : Nat} (A : Matrix n)

private theorem sum_left (l : List (Fin n)) (c : Int) (f : Fin n → Int) :
    c * total l f = total l (fun j => c * f j) := by
  induction l with
  | nil => simp [total]
  | cons j l ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.mul_add] at *
    rw [ih]

private theorem sum_right (l : List (Fin n)) (f : Fin n → Int) (c : Int) :
    total l f * c = total l (fun j => f j * c) := by
  rw [Int.mul_comm,sum_left]
  simp only [Int.mul_comm c]

/-- Each coordinate of AᵀA x is the weighted sum of the corresponding
entries of the Gram columns. -/
theorem gram_col (x : Fin n → Int) (j : Fin n) :
    gram A x j = total (List.finRange n) (fun i => x i * col A i j) := by
  unfold gram image dot col
  simp only [sum_left,sum_right]
  unfold total
  rw [Hessian.sum_exchange_int _ _ (fun t i => row A t i * x i * row A t j)]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

/-- Integral Gram identity with no normalizing factors. -/
theorem dot_gram (x y : Fin n → Int) :
    dot x (gram A y) = dot (image A x) (image A y) := by
  unfold dot gram
  simp only [sum_left]
  have rhs (t : Fin n) : image A x t * image A y t =
      total (List.finRange n) (fun i => row A t i * x i * image A y t) :=
    sum_right _ _ _
  simp only [rhs]
  unfold total
  rw [Hessian.sum_exchange_int _ _ (fun i t => x i * (image A y t * row A t i))]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

end Minc.Raw
