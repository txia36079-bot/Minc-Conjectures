import Model

namespace Minc
variable {n : Nat}

theorem range_nd (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  rw [List.getElem_finRange, List.getElem_finRange] at eq
  exact Nat.ne_of_lt lt (congrArg Fin.val eq)

namespace Laplace

theorem member (r : Fin n) : r ∈ List.finRange n := by
  have h : r.val < (List.finRange n).length := by simp
  simpa [List.getElem_finRange] using List.getElem_mem h

def sum (cs : List (Fin n)) (f : Fin n → Nat) := (cs.map f).sum

theorem add (cs : List (Fin n)) (f g : Fin n → Nat) :
    sum cs (fun i => f i + g i) = sum cs f + sum cs g := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    simp only [sum, List.map_cons, List.sum_cons] at *
    omega

theorem mul (cs : List (Fin n)) (f : Fin n → Nat) (k : Nat) :
    k * sum cs f = sum cs (fun i => k * f i) := by
  induction cs with
  | nil => simp [sum]
  | cons a cs ih =>
    simp only [sum, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]

theorem exchange (xs ys : List (Fin n)) (f : Fin n → Fin n → Nat) :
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

theorem mask (cs : List (Fin n)) (h : cs.Nodup) (i : Fin n) (f : Fin n → Nat) :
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

theorem exchange_distinct (cs : List (Fin n)) (h : cs.Nodup) (f : Fin n → Fin n → Nat) :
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

end Laplace

open Laplace in
/-- Expand along any chosen row. The inner sums run over ordered pairs
of distinct columns, so exchanging the two choices is a bijection. -/
theorem expand_row (A : Matrix n) (rs cs : List (Fin n)) (r : Fin n)
    (hr : r ∈ rs) (hc : cs.Nodup) :
    expand A rs cs =
      (cs.map fun j => A r j * expand A (rs.erase r) (cs.erase j)).sum := by
  induction rs generalizing cs with
  | nil => simp at hr
  | cons s rs ih =>
    by_cases e : s = r
    · subst s
      rw [List.erase_cons_head, expand]
    rw [List.erase_cons_tail (by simpa using e)]
    have h : r ∈ rs := (List.mem_cons.mp hr).resolve_left (Ne.symm e)
    have recStep (i : Fin n) :
        expand A rs (cs.erase i) =
        sum (cs.erase i) (fun j => A r j * expand A (rs.erase r) ((cs.erase i).erase j)) :=
      ih _ h (hc.erase i)
    rw [expand]
    change sum cs (fun i => A s i * expand A rs (cs.erase i)) =
      sum cs (fun j => A r j * expand A (s :: rs.erase r) (cs.erase j))
    have step (j : Fin n) :
        expand A (s :: rs.erase r) (cs.erase j) =
        sum (cs.erase j) (fun i => A s i * expand A (rs.erase r) ((cs.erase j).erase i)) :=
      by rw [expand]; rfl
    simp only [recStep, step, mul]
    rw [exchange_distinct cs hc (fun i j =>
      A s i * (A r j * expand A (rs.erase r) ((cs.erase i).erase j)))]
    congr 1
    funext j
    congr 1
    funext i
    rw [List.erase_comm i j, Nat.mul_left_comm]

theorem laplace_row (A : Matrix n) (r : Fin n) :
    per A = ((List.finRange n).map fun j => A r j * minor A [r] [j]).sum := by
  unfold per
  rw [expand_row A _ _ r (Laplace.member r) (range_nd n)]
  simp only [minor, (range_nd n).erase_eq_filter, List.contains_cons, List.contains_nil,
    Bool.or_false]
  rfl

end Minc
