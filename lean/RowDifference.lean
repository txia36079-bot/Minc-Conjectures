import Average
import Overlap
import OverlapBound

namespace Minc
open Average
variable {n k : Nat} (A : Matrix n) (u s : Fin n)

def rowDiff (i : Fin n) : Int := (A u i : Int) - A s i

def minorDiff (i : Fin n) : Int := (minor A [u] [i] : Int) - minor A [s] [i]

private theorem cast_total_diff (l : List (Fin n)) (f g : Fin n → Nat) :
    total l (fun j => (f j : Int) - g j) =
      ((l.map f).sum : Int) - (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.natCast_add] at *
    omega

theorem rowDiff_sum (ha : Regular A k) : total (List.finRange n) (rowDiff A u s) = 0 := by
  unfold rowDiff
  rw [cast_total_diff,ha.1 u,ha.1 s,Int.sub_self]

private theorem dot_diff (l : List (Fin n)) (x y f g : Fin n → Nat) :
    total l (fun j => ((x j : Int) - y j) * ((f j : Int) - g j)) =
      ((l.map fun j => x j * f j).sum : Int) + (l.map fun j => y j * g j).sum -
      (l.map fun j => y j * f j).sum - (l.map fun j => x j * g j).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_mul,
      Int.sub_mul,Int.mul_sub] at *
    omega

/-- The signed pairing of row and minor differences is the two-row
overlap deficit, with the common permanent denominator cleared. -/
theorem rowDiff_dot :
    total (List.finRange n) (fun j => rowDiff A u s j * minorDiff A u s j) =
      2*(per A:Int) - overlapNum A u s - overlapNum A s u := by
  unfold rowDiff minorDiff overlapNum Laplace.sum
  rw [dot_diff,← laplace_row A u,← laplace_row A s]
  omega

end Minc
