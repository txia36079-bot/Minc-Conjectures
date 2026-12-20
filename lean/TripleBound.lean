import Triple
import Curvature

namespace Minc
open Hessian
variable {n : Nat} (A : Matrix n) (u s t : Fin n)

/-- Substituting two new rows into the permanent realizes the corresponding
mixed complementary-minor form. -/
theorem form_substitute (hus : u ≠ s) (x y : Fin n → Nat) :
    form A (((List.finRange n).erase u).erase s) (List.finRange n)
      (fun i => (x i : Int)) (fun j => (y j : Int)) =
    (per (fun i => if i = u then x else if i = s then y else A i) : Int) := by
  let B : Matrix n := fun i => if i = u then x else if i = s then y else A i
  have hu : B u = x := by simp [B]
  have hs : B s = y := by simp [B, hus.symm]
  have same : ∀ i ∈ ((List.finRange n).erase u).erase s, B i = A i := by
    intro i hi
    have iu : i ≠ u := by
      intro e
      subst i
      exact (range_nd n).not_mem_erase (List.mem_of_mem_erase hi)
    have is' : i ≠ s := by
      intro e
      subst i
      exact ((range_nd n).erase u).not_mem_erase hi
    simp [B, iu, is']
  have h := form_per B u s hus
  simp only [form, Hessian.weight, hu, hs, Update.same _ _ same] at h
  exact h

private theorem bound_one (hus : u ≠ s) (v : Nat)
    (hv : form A (((List.finRange n).erase u).erase s) (List.finRange n)
      (fun i => (A t i : Int)) (fun j => (A t j : Int)) = (v : Int)) :
    v * overlapNum A u s ≤ overlapNum A u t * overlapNum A u t := by
  by_cases h : v = 0
  · simp [h]
  have hb := Int.ofNat_pos.mpr (Nat.pos_of_ne_zero h)
  rw [← hv] at hb
  have g := Hessian.reverse A _ _ (range_nd n) (two_length u s hus)
    (fun i => (A t i : Int)) (fun j => (A s j : Int)) hb
  rw [hv, form_overlap A u s hus, form_first A u s hus (A t)] at g
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_mul, overlapNum] using g)

theorem form_triple (hus : u ≠ s) (x y : Fin n → Nat) :
    form A (((List.finRange n).erase u).erase s) (List.finRange n)
      (fun i => (x i : Int)) (fun j => (y j : Int)) =
    (triple A u s t x y (A t) : Int) := by
  rw [form_substitute A u s hus x y]
  unfold triple threeRows
  congr 2
  funext i
  by_cases e : i = t <;> simp [e]

/-- Both directed upper bounds before division by the overlaps.
Here overlapNum A u s denotes the numerator of T_{su}. -/
theorem triple_bound (hus : u ≠ s) :
    triple A u s t (A t) (A t) (A t) * overlapNum A u s ≤ overlapNum A u t * overlapNum A u t ∧
    triple A u s t (A t) (A t) (A t) * overlapNum A s u ≤ overlapNum A s t * overlapNum A s t := by
  have h := form_triple A u s t hus (A t) (A t)
  refine ⟨bound_one A u s t hus _ h, bound_one A s u t hus.symm _ ?_⟩
  rw [List.erase_comm s u]
  exact h

end Minc
