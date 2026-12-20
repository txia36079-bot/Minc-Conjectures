import Triple
import OneRow
import Descent

namespace Minc
variable {n : Nat}
private theorem cubic_grouping
    (F : (Fin n → Nat) → (Fin n → Nat) → (Fin n → Nat) → Nat)
    (lin : ∀ a b c d, F (fun j => a j + b j) c d = F a c d + F b c d)
    (left : ∀ a b c, F a b c = F b a c)
    (right : ∀ a b c, F a b c = F a c b)
    (x y z : Fin n → Nat) :
    let v := fun j => x j + (y j + z j)
    F v v v = 6 * F x y z +
      3 * (F y y z + F z y z + F x x z + F x z z + F x y x + F x y y) +
      F x x x + F y y y + F z z z := by
  have lin₂ (a b c d : Fin n → Nat) :
      F c (fun j => a j + b j) d = F c a d + F c b d := by
    rw [left,lin,left a,left b]
  have lin₃ (a b c d : Fin n → Nat) :
      F c d (fun j => a j + b j) = F c d a + F c d b := by
    rw [right,lin₂,right c a,right c b]
  dsimp only
  simp only [lin,lin₂,lin₃]
  have e1 := left x y z
  have e2 := left x z y
  have e3 := left y z x
  have e4 := right x y z
  have e5 := right y z x
  have e6 := right z x y
  have e7 := left y z y
  have e8 := right y y z
  have e9 := left y z z
  have e10 := right z y z
  have e11 := right x x z
  have e12 := left x z x
  have e13 := left x z z
  have e14 := right z x z
  have e15 := left x y x
  have e16 := right x y x
  have e17 := left x y y
  have e18 := right y x y
  omega

variable (A : Matrix n) (u s t : Fin n)

theorem triple_original : triple A u s t (A u) (A s) (A t) = per A := by
  unfold triple
  apply congrArg per
  funext r
  unfold threeRows
  repeat' first | rfl | (subst r; rfl) | split

theorem triple_first (v : Fin n) :
    triple A u s t (A v) (A s) (A t) = overlapNum A u v := by
  apply one_row
  · intro r h
    simp only [threeRows,if_neg h]
    repeat' first | rfl | (subst r; rfl) | split
  · simp [threeRows]

theorem triple_second (hus : u ≠ s) (v : Fin n) :
    triple A u s t (A u) (A v) (A t) = overlapNum A s v := by
  apply one_row
  · intro r h
    simp only [threeRows,if_neg h]
    repeat' first | rfl | (subst r; rfl) | split
  · simp [threeRows,hus.symm]

theorem triple_third (hut : u ≠ t) (hst : s ≠ t) (v : Fin n) :
    triple A u s t (A u) (A s) (A v) = overlapNum A t v := by
  apply one_row
  · intro r h
    simp only [threeRows,if_neg h]
    repeat' first | rfl | (subst r; rfl) | split
  · simp [threeRows,hut.symm,hst.symm]

theorem triple_pooled :
    let v := fun j => A u j + (A s j + A t j)
    per (pooledMatrix A [u,s,t]) = triple A u s t v v v := by
  dsimp only [triple]
  apply congrArg per
  funext r j
  by_cases h : r = u
  · simp [h,pooledMatrix,threeRows]
  by_cases g : r = s
  · simp [h,g,pooledMatrix,threeRows]
  by_cases e : r = t <;> simp [h,g,e,pooledMatrix,threeRows]

/-- The 27 terms from three resampled rows, grouped by multiplicity. -/
theorem triple_expansion (hus : u ≠ s) (hut : u ≠ t) (hst : s ≠ t) :
    per (pooledMatrix A [u,s,t]) = 6 * per A +
      3 * (overlapNum A u s + overlapNum A u t + overlapNum A s u +
        overlapNum A s t + overlapNum A t u + overlapNum A t s) +
      triple A u s t (A u) (A u) (A u) + triple A u s t (A s) (A s) (A s) +
      triple A u s t (A t) (A t) (A t) := by
  have e := cubic_grouping (triple A u s t) (triple_add1 A u s t hus hut hst)
    (triple_swap12 A u s t hus hut hst) (triple_swap23 A u s t hus hut hst)
    (A u) (A s) (A t)
  dsimp only at e
  rw [triple_original, triple_first A u s t s, triple_first A u s t t,
    triple_second A u s t hus u, triple_second A u s t hus t,
    triple_third A u s t hut hst u, triple_third A u s t hut hst s] at e
  exact (triple_pooled A u s t).trans e

end Minc

namespace Minc
/-- The three-row bound (5), with the finite-population factor retained
and both sides multiplied by k³ times the permanent. -/
theorem LocalMinimum.triple_lower {n k q : Nat} {A : Matrix n} {u s t : Fin n}
    (hm : LocalMinimum A k q) (hk : 0 < k) (budget : q*3 ≤ k)
    (hus : u ≠ s) (hut : u ≠ t) (hst : s ≠ t) :
    per A * Sampling.falling (3*k) 3 ≤
      (6 * per A +
        3 * (overlapNum A u s + overlapNum A u t + overlapNum A s u +
          overlapNum A s t + overlapNum A t u + overlapNum A t s) +
        triple A u s t (A u) (A u) (A u) + triple A u s t (A s) (A s) (A s) +
        triple A u s t (A t) (A t) (A t)) * k^3 := by
  have nd : [u,s,t].Nodup := by simp [hus,hut,hst]
  have pos : 0 < [u,s,t].length := by simp
  have e := Nat.le_of_not_lt (fun h => hm.no_mean_drop hk nd pos budget
    ((strict_mean_iff nd pos).mpr h))
  rw [triple_expansion A u s t hus hut hst] at e
  exact e

end Minc
