import AllCoordinates
import MeanSchur
namespace Minc
open Kernel Average
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

theorem row_estimate (hus : u ≠ s) (i : Fin n) (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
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
      let L := M x (row A u)
      let T := tiltNum A u s i
      let G := gapNum A u s
      let R := d*((c*(A u i:Int)-(minor A [s] [i]:Int)*(A s i:Int))*(D*W)) - (U*T-c*L)
      0 < W ∧ ((P-20*m)*(U*c) ≤ P*(d*D*W) ∧ P*(d*D*W) ≤ (P+20*m)*(U*c)) ∧
      P*P*(L*L) ≤ 400*(m*m)*(U*U)*G ∧
      (2*(P*P*R))*(2*(P*P*R)) ≤ C*C*W*W*W*D*d*(c^2*G-T^2) := by
  obtain ⟨D,hd,b,hb,hw,mass,est⟩ := all_coordinates hus i bands hm hk budget width gap
  refine ⟨D,hd,b,hb,hw,mass,?_,?_⟩
  · have ps : ∀ w, 0 ≤ Schur.M (background A u s) (row A s) w w := by
      intro w
      have len : (List.finRange n).length = (rest u s).length + 2 := by
        rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm]
        exact two_length u s hus
      exact Int.sub_nonneg_of_le (Hessian.reverse A (rest u s) _ (range_nd n) len
        (row A s) w (background_positive A u s hm hk budget hus))
    have cs := Schur.cauchy _ _ ps (meanNumerator A u s i b) (row A u)
    rw [schur_gap A u s hus] at cs
    have hp := Int.ofNat_nonneg (per A)
    have l := Int.mul_le_mul_of_nonneg_left cs (Int.mul_nonneg hp hp)
    rw [← Int.mul_assoc _ _ (gapNum A u s)] at l
    exact Int.le_trans l (Int.mul_le_mul_of_nonneg_right (mean_schur i bands hm hk budget b)
      (gap_nonneg A u s hus))
  · have e := est (row A u)
    simp only [background_iu A u s i hus,schur_gap A u s hus,schur_tilt A u s i hus] at e
    exact e
end Minc
