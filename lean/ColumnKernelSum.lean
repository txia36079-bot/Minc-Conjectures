import KernelTransfer
import ColumnIdentity

namespace Minc.Kernel
variable {n : Nat} (A : Matrix n) (u s i : Fin n)

private theorem sum_scale_int (cs : List (Fin n)) (a : Int) (f : Fin n → Int) :
    (cs.map fun j => a * f j).sum = a * (cs.map f).sum := by
  induction cs with
  | nil => simp
  | cons j cs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem sum_sub_int (cs : List (Fin n)) (f g : Fin n → Int) :
    (cs.map fun j => f j - g j).sum = (cs.map f).sum - (cs.map g).sum := by
  induction cs with
  | nil => rfl
  | cons j cs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem h_entries (x y : Fin n → Int) :
    H A u s x y = ((List.finRange n).map fun j =>
      ((List.finRange n).map fun l => x j * y l * second A u s j l).sum).sum := by
  unfold H Hessian.form
  congr 2
  funext j
  congr 2
  funext l
  by_cases e : j = l
  · subst l; simp [second]
  simp only [Hessian.weight, second, if_neg e, double_erase, rest, minor]

private theorem entry_scaled (x y : Fin n → Int) (j l : Fin n) :
    ((rest u s).map fun t => (A t i : Int) * (x j * y l * entry A u s t i j l)).sum =
    x j * y l * second A u s j l -
      x i * (unitZ i j * y l * second A u s j l) -
      y i * (x j * unitZ i l * second A u s j l) := by
  simp only [Int.mul_left_comm (A _ i : Int) (x j * y l), sum_scale_int, column_identity]
  by_cases e : i = j
  · subst j
    rw [second_symm A u s l i]
    by_cases g : i = l
    · subst l; simp [second]
    simp [unitZ, unitN, g, Ne.symm g, Int.mul_assoc]
  by_cases g : i = l
  · subst l
    simp [unitZ, unitN, e, Ne.symm e, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp [unitZ, unitN, e, g, Ne.symm e, Ne.symm g]

/-- Column expansion, paired with arbitrary integral test vectors. -/
theorem column_kernel_sum (x y : Fin n → Int) :
    ((rest u s).map fun t => (A t i : Int) * bilinear A u s t i x y).sum =
      H A u s x y - x i * H A u s (unitZ i) y - y i * H A u s (unitZ i) x := by
  let C := List.finRange n
  let F := fun t j l => (A t i : Int) * (x j * y l * entry A u s t i j l)
  have ht (t : Fin n) : (A t i : Int) * bilinear A u s t i x y =
      (C.map fun j => (C.map (F t j)).sum).sum := by
    simp only [F, sum_scale_int]
    rfl
  have hj (j : Fin n) :
      ((rest u s).map fun t => (C.map (F t j)).sum).sum =
      (C.map fun l => x j * y l * second A u s j l -
        x i * (unitZ i j * y l * second A u s j l) -
        y i * (x j * unitZ i l * second A u s j l)).sum := by
    rw [Hessian.sum_exchange_int (rest u s) C (fun t l => F t j l)]
    congr 2
    funext l
    exact entry_scaled A u s i x y j l
  have ex : H A u s (unitZ i) x = H A u s x (unitZ i) := Hessian.form_symm A _ _ _ _
  simp only [ht]
  rw [Hessian.sum_exchange_int (rest u s) C (fun t j => (C.map (F t j)).sum), ex]
  simp only [hj, sum_sub_int, sum_scale_int, h_entries, C]

end Minc.Kernel
