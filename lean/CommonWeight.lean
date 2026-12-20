import FourNorm

namespace Minc

/-- Clear finitely many positive denominators with positive integral
weights. The input list may be empty or contain repeated indices. -/
theorem common_weight {ι : Type} (xs : List ι) (g : ι → Int)
    (h : ∀ t ∈ xs, 0 < g t) :
    ∃ D : Int, 0 < D ∧ ∃ b : ι → Int, ∀ t ∈ xs, 0 < b t ∧ b t * g t = D := by
  classical
  induction xs with
  | nil => exact ⟨1, by decide, fun _ => 1, by simp⟩
  | cons a xs ih =>
    obtain ⟨D,hD,b,hb⟩ := ih (fun t ht => h t (List.mem_cons_of_mem a ht))
    have ha := h a (by simp)
    refine ⟨D * g a, Int.mul_pos hD ha, fun t => if t = a then D else b t * g a, ?_⟩
    intro t ht
    by_cases e : t = a
    · subst t
      simp [hD]
    obtain ⟨p,w⟩ := hb t ((List.mem_cons.mp ht).resolve_left e)
    simp only [if_neg e]
    exact ⟨Int.mul_pos p ha, by rw [Int.mul_right_comm, w]⟩

end Minc
