import Column
import Kernel

namespace Minc.Kernel
variable {n : Nat} (A : Matrix n) (u s : Fin n)

/-- P times H^{us}, with zero diagonal. -/
def second (j l : Fin n) : Int :=
  if j = l then 0 else (minor A [u,s] [j,l] : Int)

theorem second_symm (j l : Fin n) : second A u s j l = second A u s l j := by
  have e : (fun c : Fin n => ![j,l].contains c) = (fun c : Fin n => ![l,j].contains c) := by
    funext c
    simp [List.contains_cons, Bool.or_comm]
  unfold second minor
  simp only [e, show j = l ↔ l = j from eq_comm]

def rest (a b : Fin n) := (List.finRange n).filter (fun x => ![a,b].contains x)

theorem rest_nodup (a b : Fin n) : (rest a b).Nodup :=
  List.Pairwise.filter _ (Column.range_nodup n)

theorem rest_erase (a b t : Fin n) :
    (rest a b).erase t = (List.finRange n).filter (fun x => ![a,b,t].contains x) := by
  rw [(rest_nodup a b).erase_eq_filter]
  unfold rest
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases h : x = t <;> simp [List.contains_cons, h]

theorem rest_erase_head (a b t : Fin n) :
    (rest a b).erase t = (List.finRange n).filter (fun x => ![t,a,b].contains x) := by
  rw [rest_erase]
  congr 1
  funext x
  simp [List.contains_cons, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem rest_mem {a b t : Fin n} (ha : t ≠ a) (hb : t ≠ b) : t ∈ rest a b := by
  simp [rest, Column.range_mem, List.contains_cons, ha, hb]

theorem cast_total {α : Type} (xs : List α) (f : α → Nat) :
    ((xs.map f).sum : Int) = (xs.map fun x => (f x : Int)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]

private theorem zero_total {α : Type} (xs : List α) : (xs.map fun _ => (0 : Int)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Section 5, equation (3), entrywise after multiplying by P.
The indicator terms remove the i-th row and column. -/
theorem column_identity (i j l : Fin n) :
    ((rest u s).map fun t => (A t i : Int) * entry A u s t i j l).sum =
    second A u s j l - (if i = j then second A u s l i else 0) -
      (if i = l then second A u s j i else 0) := by
  by_cases ij : i = j
  · subst j
    rw [second_symm A u s i l]
    by_cases il : i = l
    · subst l
      simp [entry, second, zero_total]
    simp [entry, il, zero_total]
  by_cases il : i = l
  · subst l
    simp [entry, ij, zero_total]
  by_cases jl : j = l
  · subst l
    simp [entry, ij, second, zero_total]
  simp only [entry, ij, il, jl, or_self, if_false, Int.sub_zero, second]
  change _ = (expand A (rest u s) (rest j l) : Int)
  rw [expand_column A _ _ i (rest_nodup u s) (rest_nodup j l) (rest_mem ij il), cast_total]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [Int.natCast_mul, rest_erase u s t, rest_erase_head j l i]
  rfl

end Minc.Kernel
