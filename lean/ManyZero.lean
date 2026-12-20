import Witness
import Denominators

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u i : Fin n} {e : Int}

/-- A repeated entry leaves fewer than k different neighbors. Any selection
of at least k rows therefore contains a zero in the same column. -/
theorem many_zero (ha : Regular A k) (hi : 2 ≤ A u i) (p : Fin n → Bool)
    (size : k ≤ ((List.finRange n).filter p).length) : ∃ s, p s = true ∧ A s i = 0 := by
  apply Classical.byContradiction
  intro bad
  have bound (l : List (Fin n)) :
      (l.filter p).length ≤ (l.map fun s => A s i).sum ∧
      (u ∈ l → (l.filter p).length < (l.map fun s => A s i).sum) := by
    induction l with
    | nil => simp
    | cons s l ih =>
      have h : p s = true → 0 < A s i :=
        fun hs => Nat.pos_of_ne_zero (fun z => bad ⟨s,hs,z⟩)
      have g : u = s → 2 ≤ A s i := fun eq => eq ▸ hi
      constructor
      · have := ih.1
        cases hs : p s <;> simp [hs] at h ⊢ <;> omega
      intro mem
      have extra : 2 ≤ A s i ∨ (l.filter p).length < (l.map fun r => A r i).sum :=
        Or.imp g ih.2 (List.mem_cons.mp mem)
      have := ih.1
      cases hs : p s <;> simp [hs] at h ⊢ <;> omega
  have lt := (bound (List.finRange n)).2 (Laplace.member u)
  rw [ha.2 i] at lt
  omega

/-- On a nonempty matrix the permanent dominates k by positivity of
first minors. In dimension zero P is one and the floor forces e² ≥ 1. -/
theorem per_le_square (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*2 ≤ k)
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) :
    (per A : Int) ≤ e*e := by
  cases n with
  | zero =>
    have p : per A = 1 := by rfl
    rw [p] at floor ⊢
    apply Int.le_of_not_gt
    intro bad
    have h := Int.mul_le_mul_of_nonneg_left (show e*e ≤ 0 by omega) (Int.ofNat_nonneg k)
    rw [Int.mul_zero] at h
    omega
  | succ n =>
    have h := hm.overlap_lower budget hk 0 0
    rw [show overlapNum A 0 0 = per A from (laplace_row A 0).symm] at h
    apply Int.le_of_mul_le_mul_left _ (show 0 < (k:Int) by omega)
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h)
      (Int.ofNat_nonneg (per A))) floor

end Minc
