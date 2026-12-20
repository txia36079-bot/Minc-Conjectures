import PolarThree
import Euler
import Slice
import Pivot

namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

private theorem mask_int (hc : cs.Nodup) (j : Fin n) (f : Fin n → Int) :
    ((cs.erase j).map f).sum = (cs.map fun k => if j = k then 0 else f k).sum := by
  rw [hc.erase_eq_filter]
  clear hc
  induction cs with
  | nil => rfl
  | cons k cs ih =>
    by_cases e : j = k
    · subst k; simpa using ih
    · simp [e, Ne.symm e, ih]

private theorem pair_exchange (hc : cs.Nodup) (f : Fin n → Fin n → Int) :
    (cs.map (fun i => ((cs.erase i).map (f i)).sum)).sum =
    (cs.map (fun j => ((cs.erase j).map (fun i => f i j)).sum)).sum := by
  simp only [mask_int cs hc]
  rw [Hessian.sum_exchange_int cs cs (fun i j => if i = j then 0 else f i j)]
  congr 2
  funext j
  congr 2
  funext i
  by_cases e : i = j
  · subst j; rfl
  · simp [e, Ne.symm e]

def quart (x y z w : Fin n → Int) : Int :=
  (cs.map fun i => x i * tri A rs (cs.erase i) y z w).sum

theorem quart_flip (x y z w : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs x y z w = quart A rs cs y x z w := by
  have factor (l : List (Fin n)) (b : Int) (f : Fin n → Int) :
      b*(l.map f).sum = (l.map fun i => b*f i).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,Int.mul_add,ih]
  simp only [quart,tri_form,factor]
  rw [pair_exchange cs hc (fun i j => x i * (y j * Hessian.form A rs ((cs.erase i).erase j) z w))]
  congr 2
  funext j
  congr 2
  funext i
  rw [List.erase_comm i j,Int.mul_left_comm]

theorem quart_middle (x y z w : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs x y z w = quart A rs cs x z y w := by
  unfold quart
  congr 2
  funext i
  rw [tri_flip A rs _ y z w (hc.erase i)]

theorem quart_swap (x y z w : Fin n → Int) :
    quart A rs cs x y z w = quart A rs cs x y w z := by
  simp only [quart,tri_swap A rs _ y z w]
end Minc.Stable
