import Exchange
namespace Minc
open Laplace
variable {n k q : Nat} (A : Matrix n) (u s i : Fin n)
def overlapNum := sum (List.finRange n) fun j => A s j * minor A [u] [j]

theorem expand_first (hus : u ≠ s) :
    minor A [u] [i] = sum (List.finRange n) fun j =>
      if j = i then 0 else A s j * minor A [u,s] [i,j] := by
  rw [first_erase, expand_row A _ _ s ((List.mem_erase_of_ne hus.symm).mpr (member s))
    ((range_nd n).erase i)]
  have h := mask (List.finRange n) (range_nd n) i
    (fun j => A s j * minor A [u,s] [i,j])
  simp only [sum, double_erase, minor] at *
  exact h

private theorem mono (cs : List (Fin n)) (f g : Fin n → Nat) (h : ∀ j, f j ≤ g j) :
    sum cs f ≤ sum cs g := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons a l ih => exact Nat.add_le_add (h a) ih

theorem averaged_swap (hm : LocalMinimum A k q) (hq : q * 2 ≤ k)
    (hus : u ≠ s) (hi : 0 < A u i) :
    minor A [u] [i] * k + per A ≤
      overlapNum A u s + minor A [s] [i] * k + 2 * minor A [u] [i] := by
  let C := List.finRange n
  have h := mono C
    (fun j => minor A [u] [i] * A s j + A s j * minor A [s] [j])
    (fun j => A s j * minor A [u] [j] + minor A [s] [i] * A s j +
      2 * (if j = i then 0 else A s j * minor A [u,s] [i,j])) (by
      intro j
      by_cases e : j = i
      · subst j; simp [Nat.mul_comm, Nat.add_comm]
      by_cases b : A s j = 0
      · simp [b,e]
      have ht := Nat.mul_le_mul_left (A s j)
        (hm.single_swap hq hus (Ne.symm e) hi (Nat.pos_of_ne_zero b))
      dsimp only
      rw [if_neg e, Nat.mul_comm (minor A [u] [i]), Nat.mul_comm (minor A [s] [i]),
        Nat.mul_left_comm 2]
      simpa only [Nat.mul_add] using ht)
  have hs : sum C (A s) = k := hm.1.1 s
  have hp : sum C (fun j => A s j * minor A [s] [j]) = per A := (laplace_row A s).symm
  rw [Laplace.add, Laplace.add, Laplace.add, ← Laplace.mul, ← Laplace.mul C _ (minor A [s] [i]),
    ← Laplace.mul C _ 2, hs, hp, ← expand_first A u s i hus] at h
  exact h
end Minc
