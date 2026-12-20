import Overlap
import Lorentz

namespace Minc
variable {n : Nat} (A : Matrix n) (u s : Fin n)
open Hessian

private theorem cast_laplace (cs : List (Fin n)) (f : Fin n → Nat) :
    (Laplace.sum cs f : Int) = (cs.map fun i => (f i : Int)).sum := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    simp only [Laplace.sum, List.map_cons, List.sum_cons, Int.natCast_add] at *
    rw [ih]

/-- A second-minor form evaluated against row s recovers the first minors of row u. -/
theorem form_first (hus : u ≠ s) (x : Fin n → Nat) :
    form A (((List.finRange n).erase u).erase s) (List.finRange n)
      (fun i => (x i : Int)) (fun j => (A s j : Int)) =
    (Laplace.sum (List.finRange n) (fun i => x i * minor A [u] [i]) : Int) := by
  rw [cast_laplace]
  unfold form
  congr 2
  funext i
  rw [expand_first A u s i hus, Laplace.mul, cast_laplace]
  congr 2
  funext j
  by_cases h : i = j
  · subst j
    simp
  simp only [Hessian.weight, if_neg h, if_neg (Ne.symm h), double_erase, minor, Int.natCast_mul, Int.mul_assoc]

theorem form_overlap (hus : u ≠ s) :
    form A (((List.finRange n).erase u).erase s) (List.finRange n)
      (fun i => (A s i : Int)) (fun j => (A s j : Int)) = (overlapNum A u s : Int) :=
  form_first A u s hus (A s)

theorem form_per (hus : u ≠ s) :
    form A (((List.finRange n).erase u).erase s) (List.finRange n)
      (fun i => (A u i : Int)) (fun j => (A s j : Int)) = (per A : Int) := by
  rw [form_first A u s hus (A u), laplace_row A u]
  rfl

theorem two_length (hus : u ≠ s) :
    (List.finRange n).length = (((List.finRange n).erase u).erase s).length + 2 := by
  have h := (List.mem_erase_of_ne hus.symm).mpr (Laplace.member s)
  have p := List.length_pos_of_mem h
  rw [List.length_erase_of_mem h, List.length_erase_of_mem (Laplace.member u)]
  rw [List.length_erase_of_mem (Laplace.member u)] at p
  omega

/-- Lemma 2.1, cleared of the factor P². No regularity assumption is needed. -/
theorem curvature (hus : u ≠ s) :
    overlapNum A u s * overlapNum A s u ≤ per A * per A := by
  by_cases hz : overlapNum A s u = 0
  · simp [hz]
  let b := fun i => (A u i : Int)
  let x := fun i => (A s i : Int)
  have bb : form A (((List.finRange n).erase u).erase s) (List.finRange n) b b =
      (overlapNum A s u : Int) := by
    rw [List.erase_comm u s]
    exact form_overlap A s u hus.symm
  have hb : 0 < form A (((List.finRange n).erase u).erase s) (List.finRange n) b b := by
    rw [bb]
    exact Int.ofNat_pos.mpr (Nat.pos_of_ne_zero hz)
  have h := Hessian.reverse A _ _ (range_nd n) (two_length u s hus) b x hb
  rw [bb, show form A (((List.finRange n).erase u).erase s) (List.finRange n) x x =
    (overlapNum A u s : Int) from form_overlap A u s hus,
    show form A (((List.finRange n).erase u).erase s) (List.finRange n) b x =
    (per A : Int) from form_per A u s hus] at h
  rw [Nat.mul_comm]
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_mul] using h)

end Minc
