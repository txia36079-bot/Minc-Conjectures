import TestImage
import SupportEntry

namespace Minc.Raw
variable {n k q : Nat} {A : Matrix n} {e : Int}

private theorem list_maximizer {α : Type} (l : List α) (a : α) (f : α → Nat) :
    ∃ x : α, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => exact ⟨a,by simp⟩
  | cons b l ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases h : f b ≤ f x
    · refine ⟨x,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e | m
      · exact e.symm ▸ h
      · exact hx y m
    · refine ⟨b,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e | m
      · subst y; exact Nat.le_refl _
      · exact Nat.le_trans (hx y m) (by omega)

theorem max_entry (A : Matrix n) (i : Fin n) :
    ∃ r j, ∀ t c, A t c ≤ A r j := by
  let l := List.finRange n
  obtain ⟨⟨r,j⟩,h⟩ := list_maximizer (l.flatMap fun t => l.map fun c => (t,c))
    (i,i) (fun p => A p.1 p.2)
  refine ⟨r,j,?_⟩
  intro t c
  exact h (t,c) (List.mem_flatMap.mpr ⟨t,Laplace.member t,
    List.mem_map.mpr ⟨c,Laplace.member c,rfl⟩⟩)

/-- The maximum entry bound controls the image of a two-column test
vector uniformly over all columns. -/
theorem image_scaled (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (i a : Fin n) :
    (per A:Int)^2*dot (image A (test i a)) (image A (test i a)) ≤
      8000000*(k:Int)*k*e*e := by
  obtain ⟨r,j,cap⟩ := max_entry A i
  have entry := support_entry hm hk hn budget nn width floor supp r j
  have size := image_test_bound A hm.1 cap i a
  have pos := Int.ofNat_nonneg (per A)
  rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left size (Int.mul_nonneg pos pos))
  rw [Int.mul_left_comm]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left entry
    (Int.mul_nonneg (by decide) (Int.ofNat_nonneg k)))
  suffices eq : 2*(k:Int)*(400*(k:Int)*(100*e)*(100*e)) = 8000000*(k:Int)*k*e*e by omega
  rw [show (8000000 : Int) = 2*400*100*100 by decide]
  ac_rfl

end Minc.Raw
