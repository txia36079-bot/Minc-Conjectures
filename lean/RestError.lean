import RawEnergy

namespace Minc.Raw
open Average Kernel
variable {n k : Nat} {A : Matrix n} {u s : Fin n}

private theorem perm_total {l r : List (Fin n)} (p : l.Perm r) (f : Fin n → Int) :
    total l f = total r f := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp only [total,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [total,List.map_cons,List.sum_cons]; omega
  | trans _ _ h g => exact h.trans g

theorem rest_difference (hus : u ≠ s) (f : Fin n → Int) :
    total (List.finRange n) f - total (rest u s) f = f u + f s := by
  have p : (List.finRange n).Perm (u::s::rest u s) := by
    unfold rest
    rw [← double_erase]
    exact (List.perm_cons_erase (Laplace.member u)).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne hus.symm).mpr (Laplace.member s))).cons u)
  rw [perm_total p]
  change f u + (f s + total (rest u s) f) - total (rest u s) f = _
  omega

/-- Only positive entries of the column require pointwise bounds. -/
theorem rest_error (_ha : Regular A k) (hus : u ≠ s) (i : Fin n)
    (f : Fin n → Int) (B : Int) (_hB : 0 ≤ B)
    (hf : ∀ t, 0 < A t i → -B ≤ f t ∧ f t ≤ B) :
    let E := total (List.finRange n) (fun t => (A t i:Int)*f t) -
      total (rest u s) (fun t => (A t i:Int)*f t);
    -(((A u i:Int)+A s i)*B) ≤ E ∧ E ≤ ((A u i:Int)+A s i)*B := by
  have bound (t : Fin n) :
      -((A t i:Int)*B) ≤ (A t i:Int)*f t ∧ (A t i:Int)*f t ≤ (A t i:Int)*B := by
    by_cases h : 0 < A t i
    · rw [← Int.mul_neg]
      exact ⟨Int.mul_le_mul_of_nonneg_left (hf t h).1 (Int.ofNat_nonneg _),
        Int.mul_le_mul_of_nonneg_left (hf t h).2 (Int.ofNat_nonneg _)⟩
    simp [Nat.eq_zero_of_not_pos h]
  dsimp only
  rw [rest_difference hus,Int.add_mul]
  have h1 := bound u
  have h2 := bound s
  omega

theorem rest_upper (ha : Regular A k) (u s i : Fin n) :
    ((rest u s).map fun t => A t i).sum ≤ k := by
  rw [← ha.2 i]
  exact Hall.cover _ _ _ (rest_nodup u s) (fun t _ _ => Laplace.member t)

end Minc.Raw
