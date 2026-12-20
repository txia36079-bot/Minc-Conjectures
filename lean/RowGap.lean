import Coordinate
import TripleBound

namespace Minc
open Hessian
variable {n : Nat} (A : Matrix n) (u s t i : Fin n)

/-- Mixed second-minor form with row t and a coordinate vector. -/
def rowCross : Int :=
  form A (((List.finRange n).erase u).erase s) (List.finRange n)
    (fun j => (A t j : Int)) (unitZ i)

def rowTilt : Int :=
  (overlapNum A u t : Int) * minor A [u] [i] - (overlapNum A u s : Int) * rowCross A u s t i

def rowGap : Int :=
  (overlapNum A u t : Int) * overlapNum A u t -
    (overlapNum A u s : Int) * triple A u s t (A t) (A t) (A t)

theorem row_gap_nonneg (hus : u ≠ s) : 0 ≤ rowGap A u s t := by
  have h := (triple_bound A u s t hus).1
  rw [Nat.mul_comm] at h
  exact Int.sub_nonneg_of_le (by simpa only [Int.natCast_mul] using Int.ofNat_le.mpr h)

/-- Schur Cauchy bound with row s as the reference direction. -/
theorem row_gap_bound (hus : u ≠ s) (hp : 0 < overlapNum A u s) :
    rowTilt A u s t i * rowTilt A u s t i ≤
      rowGap A u s t * ((minor A [u] [i] : Int) * minor A [u] [i]) := by
  let C := List.finRange n
  let R := (C.erase u).erase s
  let B := asForm A R C
  let a := fun j => (A s j : Int)
  let x := fun j => (A t j : Int)
  let e := unitZ i
  have aa : B.K a a = (overlapNum A u s : Int) := form_overlap A u s hus
  have ax : B.K a x = (overlapNum A u t : Int) :=
    (B.symm _ _).trans (form_first A u s hus (A t))
  have ae : B.K a e = (minor A [u] [i] : Int) := (B.symm _ _).trans (unit_first A u s i hus)
  have ee : B.K e e = 0 := unit_diag A i R C
  have xx : B.K x x = (triple A u s t (A t) (A t) (A t) : Int) :=
    form_triple A u s t hus (A t) (A t)
  have xe : B.K x e = rowCross A u s t i := rfl
  have ps (z : Fin n → Int) : 0 ≤ Schur.M B a z z := by
    have pos : 0 < B.K a a := aa.symm ▸ Int.ofNat_pos.mpr hp
    exact Int.sub_nonneg_of_le (Hessian.reverse A R C (range_nd n) (two_length u s hus) a z pos)
  have h := Schur.cauchy B a ps x e
  simp only [Schur.M, aa, ax, ae, ee, xx, xe, Int.mul_zero, Int.sub_zero] at h
  exact h

end Minc
