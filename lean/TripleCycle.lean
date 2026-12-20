import TripleBound

namespace Minc
variable {n : Nat} (A : Matrix n) (u s t : Fin n)

private theorem cycle_equal (x : Fin n → Nat) :
    triple A u s t x x x = triple A s t u x x x := by
  unfold triple
  congr 1
  funext i
  unfold threeRows
  by_cases h : i = u
  · simp [h]
  · simp [h]

private theorem int_bound {v a b : Nat} (h : v * a ≤ b * b) :
    (v : Int) * a ≤ (b : Int) * b := by
  simpa only [Int.natCast_mul] using Int.ofNat_le.mpr h

/-- Six directed three-row bounds, all using the same ordered row slots.
The two inequalities in each pair control the same diagonal value. -/
theorem triple_cycle (hus : u ≠ s) (hut : u ≠ t) (hst : s ≠ t) :
    (triple A u s t (A t) (A t) (A t) : Int) * overlapNum A u s ≤
      (overlapNum A u t : Int) * overlapNum A u t ∧
    (triple A u s t (A t) (A t) (A t) : Int) * overlapNum A s u ≤
      (overlapNum A s t : Int) * overlapNum A s t ∧
    (triple A u s t (A u) (A u) (A u) : Int) * overlapNum A s t ≤
      (overlapNum A s u : Int) * overlapNum A s u ∧
    (triple A u s t (A u) (A u) (A u) : Int) * overlapNum A t s ≤
      (overlapNum A t u : Int) * overlapNum A t u ∧
    (triple A u s t (A s) (A s) (A s) : Int) * overlapNum A t u ≤
      (overlapNum A t s : Int) * overlapNum A t s ∧
    (triple A u s t (A s) (A s) (A s) : Int) * overlapNum A u t ≤
      (overlapNum A u s : Int) * overlapNum A u s := by
  have ht := triple_bound A u s t hus
  have hu := triple_bound A s t u hst
  have hs := triple_bound A t u s hut.symm
  rw [← cycle_equal A u s t] at hu
  rw [cycle_equal A t u s] at hs
  exact ⟨int_bound ht.1, int_bound ht.2, int_bound hu.1, int_bound hu.2,
    int_bound hs.1, int_bound hs.2⟩

end Minc
