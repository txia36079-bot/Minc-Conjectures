import Model
import Laplace

namespace Minc
variable {n : Nat}

namespace Variation
def sum (cs : List (Fin n)) (f : Fin n → Int) := (cs.map f).sum

theorem add (cs : List (Fin n)) (f g : Fin n → Int) :
    sum cs (fun i => f i + g i) = sum cs f + sum cs g := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    simp only [sum, List.map_cons, List.sum_cons] at *
    omega

theorem mul (cs : List (Fin n)) (f : Fin n → Int) (k : Int) :
    k * sum cs f = sum cs (fun i => k * f i) := by
  induction cs with
  | nil => simp [sum]
  | cons a cs ih =>
    simp only [sum, List.map_cons, List.sum_cons, Int.mul_add] at *
    rw [ih]

theorem exchange (xs ys : List (Fin n)) (f : Fin n → Fin n → Int) :
    sum xs (fun i => sum ys (f i)) =
    sum ys (fun j => sum xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [sum] using ih
  | cons x xs ih =>
    change sum ys (f x) + sum xs (fun i => sum ys (f i)) =
      sum ys (fun j => f x j + sum xs (fun i => f i j))
    rw [add, ih]

theorem mask (cs : List (Fin n)) (h : cs.Nodup) (i : Fin n) (f : Fin n → Int) :
    sum (cs.erase i) f = sum cs (fun j => if j = i then 0 else f j) := by
  rw [h.erase_eq_filter]
  clear h
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    by_cases ha : a = i
    · subst a
      simpa [sum] using ih
    · simp [sum, ha] at *
      exact ih

theorem exchange_distinct (cs : List (Fin n)) (h : cs.Nodup) (f : Fin n → Fin n → Int) :
    sum cs (fun i => sum (cs.erase i) (f i)) =
    sum cs (fun j => sum (cs.erase j) (fun i => f i j)) := by
  simp only [mask cs h]
  rw [exchange cs cs (fun i j => if j = i then 0 else f i j)]
  congr 1
  funext j
  congr 1
  funext i
  by_cases hji : j = i
  · subst j
    rfl
  · simp [hji, Ne.symm hji]

end Variation

def variation (A : Matrix n) (D : Fin n → Fin n → Int) (rs cs : List (Fin n)) : Int :=
  (rs.map fun i => (cs.map fun j => D i j * (expand A (rs.erase i) (cs.erase j):Int)).sum).sum

open Variation

private theorem expand_int (A : Matrix n) (r : Fin n) (rs cs : List (Fin n)) :
    (expand A (r::rs) cs:Int) =
      sum cs (fun j => (A r j:Int)*expand A rs (cs.erase j)) := by
  have cast (l : List (Fin n)) (f : Fin n → Nat) :
      ((l.map f).sum:Int) = sum l (fun i => (f i:Int)) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [sum,List.map_cons,List.sum_cons,Int.natCast_add] at *
      rw [ih]
  rw [expand,cast]
  simp only [Int.natCast_mul]

theorem variation_cons (A : Matrix n) (D : Fin n → Fin n → Int) (r : Fin n)
    (rs cs : List (Fin n)) (hr : (r::rs).Nodup) (hc : cs.Nodup) :
    variation A D (r::rs) cs =
    (cs.map fun j => D r j * (expand A rs (cs.erase j):Int) +
      (A r j:Int)*variation A D rs (cs.erase j)).sum := by
  unfold variation
  rw [List.map_cons,List.sum_cons,List.erase_cons_head]
  change _ = sum cs (fun j => D r j * (expand A rs (cs.erase j):Int) + (A r j:Int)*variation A D rs (cs.erase j))
  rw [add cs (fun j => D r j * (expand A rs (cs.erase j):Int))
    (fun j => (A r j:Int)*variation A D rs (cs.erase j))]
  congr 1
  let f (i j) := (A r j:Int)*sum (cs.erase j)
    (fun l => D i l*(expand A (rs.erase i) ((cs.erase j).erase l):Int))
  have recStep (i : Fin n) (hi : i ∈ rs) :
      sum cs (fun l => D i l * (expand A ((r::rs).erase i) (cs.erase l):Int)) =
      sum cs (f i) := by
    have ne : r ≠ i := fun h => (List.nodup_cons.mp hr).1 (h ▸ hi)
    rw [List.erase_cons_tail (by simpa using ne)]
    simp only [expand_int,mul]
    rw [exchange_distinct cs hc (fun l j =>
      D i l * ((A r j:Int)*expand A (rs.erase i) ((cs.erase l).erase j)))]
    congr 1
    funext j
    unfold f
    rw [mul]
    congr 1
    funext l
    rw [List.erase_comm j l,Int.mul_left_comm]
  have changeRow := List.map_congr_left (l := rs) recStep
  change sum rs (fun i => sum cs (fun l => D i l * (expand A ((r::rs).erase i) (cs.erase l):Int))) = _
  exact (congrArg List.sum changeRow).trans ((exchange rs cs f).trans (by
    unfold variation
    change sum cs (fun j => sum rs (fun i => f i j)) =
      sum cs (fun j => (A r j:Int)*sum rs (fun i => sum (cs.erase j)
        (fun l => D i l*(expand A (rs.erase i) ((cs.erase j).erase l):Int))))
    congr 1
    funext j
    rw [mul]))
end Minc
