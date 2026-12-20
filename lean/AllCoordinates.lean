import RowCoordinates
import ShiftEstimate

namespace Minc
open Kernel Average
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

theorem all_coordinates (hus : u ≠ s) (i : Fin n) (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (width : 1000*m ≤ (per A : Int)) (gap : A u i + A s i < k) :
    ∃ D : Int, 0 < D ∧ ∃ b : Fin n → Int,
      (∀ t ∈ rest u s, 0 < b t ∧ (0 < A t i → b t*gNum A u s t i = D)) ∧
      let W := total (rest u s) (fun t => (A t i:Int)*b t)
      let x := meanNumerator A u s i b
      let P := (per A : Int)
      let C := 440*440*8000*m*m
      let d := (overlapNum A u s : Int)
      let c := (minor A [u] [i] : Int)
      let U := H A u s (row A s) x
      let M := Schur.M (background A u s) (row A s)
      0 < W ∧ ((P-20*m)*(U*c) ≤ P*(d*D*W) ∧ P*(d*D*W) ≤ (P+20*m)*(U*c)) ∧
      ∀ y : Fin n → Int,
        let R := d*((c*y i-H A u s (unitZ i) y*(A s i:Int))*(D*W)) -
          (U*M (unitZ i) y-c*M x y)
        (2*(P*P*R))*(2*(P*P*R)) ≤ C*C*W*W*W*D*d*(c^2*M y y-(M (unitZ i) y)^2) := by
  obtain ⟨D,hd,b,hb,hw,h⟩ := mean_comparison i bands hm hk budget width gap
  refine ⟨D,hd,b,hb,hw,?_,?_⟩
  · simpa only [background_ss A u s hus,background_is A u s i hus] using
      coordinate_mass i bands hm hk budget width D b hb
  · intro y
    have e := Schur.shift_estimate (background A u s) (row A s) (unitZ i) y
      (meanNumerator A u s i b) i (per A) (440*440*8000*m*m)
      (total (rest u s) (fun t => (A t i:Int)*b t)) D
      (background_positive A u s hm hk budget hus) h
    simp only [background_eval,background_ss A u s hus,background_is A u s i hus] at e
    exact e
end Minc
