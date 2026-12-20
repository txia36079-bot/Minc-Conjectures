import Laplace

/-! Complementary permanents on arbitrary remaining columns.
Weights are used only on the indicated column list. -/
namespace Minc.Hessian
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

def weight (i j : Fin n) : Nat :=
  if i = j then 0 else expand A rs ((cs.erase i).erase j)

@[simp] theorem diag (i : Fin n) : weight A rs cs i i = 0 := by simp [weight]

theorem symm (i j : Fin n) : weight A rs cs i j = weight A rs cs j i := by
  unfold weight
  simp only [List.erase_comm i j, show i = j ↔ j = i from eq_comm]

theorem expand_positive (hlen : cs.length = rs.length)
    (ha : ∀ r ∈ rs, ∀ c ∈ cs, 0 < A r c) : 0 < expand A rs cs := by
  induction rs generalizing cs with
  | nil =>
    have : cs = [] := List.eq_nil_of_length_eq_zero hlen
    subst cs
    simp [expand]
  | cons r rs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have h₁ := ha r (by simp) c (by simp)
      have h₂ := ih cs (by simpa using hlen)
        (fun u hu j hj => ha u (List.mem_cons_of_mem r hu) j (List.mem_cons_of_mem c hj))
      rw [expand, List.map_cons, List.sum_cons, List.erase_cons_head]
      exact Nat.add_pos_left (Nat.mul_pos h₁ h₂) _

theorem offdiag (hlen : cs.length = rs.length + 2)
    (ha : ∀ r ∈ rs, ∀ c ∈ cs, 0 < A r c)
    {i j : Fin n} (hi : i ∈ cs) (hj : j ∈ cs) (hne : i ≠ j) :
    0 < weight A rs cs i j := by
  rw [weight, if_neg hne]
  apply expand_positive
  · rw [List.length_erase_of_mem ((List.mem_erase_of_ne (Ne.symm hne)).mpr hj),
      List.length_erase_of_mem hi]
    omega
  · intro r hr c hc
    exact ha r hr c (List.mem_of_mem_erase (List.mem_of_mem_erase hc))

/-- Delete the first remaining row and its assigned column. -/
theorem step (r i j : Fin n) :
    weight A (r :: rs) cs i j =
      (((cs.erase i).erase j).map fun l => A r l * weight A rs (cs.erase l) i j).sum := by
  by_cases e : i = j
  · subst j
    simp only [diag, Nat.mul_zero]
    generalize (cs.erase i).erase i = xs
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
  simp only [weight, if_neg e, expand]
  congr 2
  funext l
  rw [List.erase_comm j l, List.erase_comm i l]

/-- Same recurrence on the full list, setting the two missing terms to zero. -/
theorem step_mask (hc : cs.Nodup) (r i j : Fin n) :
    weight A (r :: rs) cs i j =
      (cs.map fun l => if l = i then 0 else if l = j then 0
       else A r l * weight A rs (cs.erase l) i j).sum := by
  rw [step]
  exact (Laplace.mask _ (hc.erase i) j _).trans (Laplace.mask cs hc i _)

def form (x y : Fin n → Int) : Int :=
  (cs.map fun i => (cs.map fun j => x i * y j * (weight A rs cs i j : Int)).sum).sum

end Minc.Hessian
