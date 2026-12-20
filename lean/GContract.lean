import Coordinate
import Contract

namespace Minc
variable {n : Nat}

theorem unit_pick (i : Fin n) (l : List (Fin n)) (f : Fin n → Int)
    (nd : l.Nodup) (mem : i ∈ l) :
    (l.map fun j => unitZ i j * f j).sum = f i := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨out,d⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons]
    by_cases e : j = i
    · subst j
      have z (m : List (Fin n)) (no : i ∉ m) : (m.map fun a => unitZ i a * f a).sum = 0 := by
        induction m with
        | nil => rfl
        | cons a m rec =>
          have ne : a ≠ i := fun h => no (List.mem_cons.mpr (Or.inl (Eq.symm h)))
          rw [List.map_cons, List.sum_cons, rec (fun h => no (List.mem_cons_of_mem a h))]
          simp [unitZ,unitN,ne]
      rw [z l out]
      simp [unitZ,unitN]
    rw [ih d ((List.mem_cons.mp mem).resolve_left (Ne.symm e))]
    simp [unitZ,unitN,e]

variable (A : Matrix n) (u s t i : Fin n)

/-- A coordinate of the two-row Hessian is the contraction of the
three-row kernel against the missing row. All denominators are cleared. -/
theorem g_contract_vec (htu : t ≠ u) (hts : t ≠ s) (x : Fin n → Int) :
    Hessian.form A (((List.finRange n).erase u).erase s) (List.finRange n) x (unitZ i) =
      Kernel.bilinear A u s t i x (Kernel.row A t) := by
  rw [Kernel.bilinear_contract A u s t i htu hts]
  unfold Hessian.form
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  let W := Hessian.weight A (((List.finRange n).erase u).erase s) (List.finRange n)
  have h := unit_pick i (List.finRange n) (fun l => x j * (W j l : Int))
    (range_nd n) (Laplace.member i)
  have e : (W j i : Int) = Kernel.second A u s j i := by
    by_cases e : j = i
    · subst j
      simp [W,Kernel.second]
    simp only [W,Hessian.weight,if_neg e,Kernel.second,double_erase,minor]
  simp only [e] at h
  simpa only [W,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h

theorem g_contract (htu : t ≠ u) (hts : t ≠ s) :
    Hessian.form A (((List.finRange n).erase u).erase s) (List.finRange n)
      (fun j => (A t j : Int)) (unitZ i) =
      Kernel.bilinear A u s t i (Kernel.row A t) (Kernel.row A t) :=
  g_contract_vec A u s t i htu hts (Kernel.row A t)

end Minc
