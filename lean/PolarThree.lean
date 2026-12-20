import Euler
import Slice
import Pivot

namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

/-- Ordered free-column expansion. The convention of zero diagonal in the
second-minor kernel removes repeated indices in the two inner sums. -/
def tri (x y z : Fin n → Int) : Int :=
  (cs.map fun i => ((cs.erase i).map fun j => ((cs.erase i).map fun k =>
    x i * y j * z k * (Hessian.weight A rs (cs.erase i) j k : Int)).sum).sum).sum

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

theorem tri_distinct (x y z : Fin n → Int) (hc : cs.Nodup) :
    tri A rs cs x y z =
      (cs.map fun i => ((cs.erase i).map fun j => (((cs.erase i).erase j).map fun k =>
        x i * y j * z k * (expand A rs (((cs.erase i).erase j).erase k) : Int)).sum).sum).sum := by
  unfold tri
  congr 2
  funext i
  congr 2
  funext j
  rw [mask_int (cs.erase i) (hc.erase i) j]
  congr 2
  funext k
  by_cases e : j = k
  · subst k; simp
  simp [Hessian.weight, e]

theorem tri_flip (x y z : Fin n → Int) (hc : cs.Nodup) :
    tri A rs cs x y z = tri A rs cs y x z := by
  rw [tri_distinct A rs cs x y z hc, tri_distinct A rs cs y x z hc]
  rw [pair_exchange cs hc (fun i j => (((cs.erase i).erase j).map fun k =>
    x i * y j * z k * (expand A rs (((cs.erase i).erase j).erase k) : Int)).sum)]
  congr 2
  funext j
  congr 2
  funext i
  simp only [List.erase_comm i j, Int.mul_comm (x i) (y j)]

private theorem factor_int (b : Int) (f : Fin n → Int) :
    (cs.map fun j => b * f j).sum = b * (cs.map f).sum := by
  induction cs with
  | nil => simp
  | cons j cs ih => simp only [List.map_cons, List.sum_cons, Int.mul_add, ih]

theorem tri_form (x y z : Fin n → Int) :
    tri A rs cs x y z = (cs.map fun i => x i * Hessian.form A rs (cs.erase i) y z).sum := by
  simp only [tri, Hessian.form, Int.mul_assoc, factor_int]

theorem tri_swap (x y z : Fin n → Int) :
    tri A rs cs x y z = tri A rs cs x z y := by
  simp only [tri_form, Hessian.form_symm A rs _ y z]

theorem tri_rot (x y z : Fin n → Int) (hc : cs.Nodup) :
    tri A rs cs x y z = tri A rs cs z x y := by
  rw [tri_swap A rs cs x y z, tri_flip A rs cs x z y hc]

theorem tri_contract (r : Fin n) (y z : Fin n → Int) (hc : cs.Nodup) :
    tri A rs cs (fun i => (A r i : Int)) y z = Hessian.form A (r :: rs) cs y z := by
  rw [tri_form]
  exact (Hessian.step_form A rs cs r hc y z).symm

end Minc.Stable
