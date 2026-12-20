import Column
import Laplace
import Cut
namespace Minc
open Cut
variable {n : Nat}

theorem total_perm {α : Type} {l m : List α} (h : l.Perm m) (f : α → Nat) :
    total l f = total m f := by
  unfold total
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

def weight (A : Matrix n) : Matrix n := fun r j => A r j * minor A [r] [j]

theorem balanced (A : Matrix n) : Regular (weight A) (per A) :=
  ⟨fun r => (laplace_row A r).symm, fun j => (column_laplace A j).symm⟩

/-- Section 4, (2), after canceling the common scale k/P. -/
theorem cut_balance (A : Matrix n) {k : Nat} (h : Regular A k)
    (p : Fin n → Bool) :
    let C := List.finRange n
    let S := C.filter p
    let T := C.filter (fun x => !p x)
    total S (fun v => total T (fun w => total C (fun j => A v j * A w j * minor A [v] [j]))) =
    total S (fun v => total T (fun w => total C (fun j => A v j * A w j * minor A [w] [j]))) := by
  intro C S T
  have hp : (S ++ T).Perm C := List.filter_append_perm p C
  apply equation3 S T C A (fun v j => minor A [v] [j]) k (per A)
  · exact h.1
  · exact fun j => (total_perm hp _).trans (h.2 j)
  · exact (balanced A).1
  · exact fun j => (total_perm hp _).trans ((balanced A).2 j)
end Minc
