import AllCoordinates
import MeanSchur

namespace Minc
open Kernel Average
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

namespace Kernel
variable (A : Matrix n) (u s i j : Fin n)

theorem schur_ij (hus : u ≠ s) :
    Schur.M (background A u s) (row A s) (unitZ i) (unitZ j) =
      (minor A [u] [i] : Int)*minor A [u] [j] - (overlapNum A u s : Int)*second A u s i j := by
  unfold Schur.M
  rw [(background A u s).symm (row A s) (unitZ i),
    (background A u s).symm (row A s) (unitZ j)]
  simp only [background_eval, background_ss A u s hus, background_ij A u s i j hus,
    background_is A u s i hus, background_is A u s j hus]

theorem schur_jj (hus : u ≠ s) :
    Schur.M (background A u s) (row A s) (unitZ j) (unitZ j) =
      (minor A [u] [j] : Int)*minor A [u] [j] := by
  rw [schur_ij A u s j j hus]
  simp [second]

end Kernel

/-- One common choice of denominator and weights works for every
coordinate distinct from the reference column. -/
theorem unit_estimate (hus : u ≠ s) (i : Fin n) (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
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
      ∀ j, j ≠ i →
        let cj := (minor A [u] [j] : Int)
        let h := second A u s i j
        let L := M x (unitZ j)
        let T := c*cj-d*h
        let G := cj*cj
        let R := d*((-(h*(A s i:Int)))*(D*W)) - (U*T-c*L)
        P*P*(L*L) ≤ 400*(m*m)*(U*U)*G ∧
        (2*(P*P*R))*(2*(P*P*R)) ≤ C*C*W*W*W*D*d*(c^2*G-T^2) := by
  obtain ⟨D,hd,b,hb,hw,mass,est⟩ := all_coordinates hus i bands hm hk budget width gap
  refine ⟨D,hd,b,hb,hw,mass,?_⟩
  intro j hji
  constructor
  · have ps : ∀ w, 0 ≤ Schur.M (background A u s) (row A s) w w := by
      intro w
      have len : (List.finRange n).length = (rest u s).length + 2 := by
        rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm]
        exact two_length u s hus
      exact Int.sub_nonneg_of_le (Hessian.reverse A (rest u s) _ (range_nd n) len
        (row A s) w (background_positive A u s hm hk budget hus))
    have cs := Schur.cauchy _ _ ps (meanNumerator A u s i b) (unitZ j)
    have hp := Int.ofNat_nonneg (per A)
    have l := Int.mul_le_mul_of_nonneg_left cs (Int.mul_nonneg hp hp)
    rw [← Int.mul_assoc _ _ (Schur.M _ _ (unitZ j) (unitZ j))] at l
    have v := Int.le_trans l (Int.mul_le_mul_of_nonneg_right
      (mean_schur i bands hm hk budget b) (ps (unitZ j)))
    rw [schur_jj A u s j hus] at v
    exact v
  · have e := est (unitZ j)
    have zj : unitZ j i = 0 := by simp [unitZ,unitN,hji.symm]
    simp only [zj,Int.mul_zero,Int.zero_sub,background_ij A u s i j hus,
      schur_jj A u s j hus,schur_ij A u s i j hus] at e
    exact e

end Minc
