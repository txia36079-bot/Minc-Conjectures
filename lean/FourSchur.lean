import FourContract
import TriAlgebra

namespace Minc.Kernel
open Stable
variable {n : Nat} (A : Matrix n) (u s t v i : Fin n)

/-- P times the scalar g_t. -/
def gNum := bilinear A u s t i (row A t) (row A t)

def fourForm := tri_as_form A (((rest u s).erase t).erase v)
  ((List.finRange n).erase i) ((range_nd n).erase i)

/-- One term of the pair, after multiplying away the normalization. -/
theorem four_term (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t)
    (z : Fin n → Int) (hz : four A u s t v i (row A v) (row A t) z = 0) :
    let Gt := gNum A u s t i
    let a := fun j => Gt * row A v j
    Gt * schur A u s t i (row A v) z = -four A u s t v i a a z := by
  intro Gt a
  rw [four_contract A u s t v i hvu hvs hvt] at hz
  have scale :
      four A u s t v i a a z =
      Gt * (Gt * bilinear A u s t i (row A v) z) := by
    rw [← four_contract A u s t v i hvu hvs hvt]
    unfold a four
    rw [tri_scale, tri_scale₂ _ _ _ _ _ _ _ ((range_nd n).erase i)]
  rw [scale]
  change Gt * (bilinear A u s t i (row A t) (row A v) *
    bilinear A u s t i (row A t) z - Gt * bilinear A u s t i (row A v) z) = _
  rw [hz, Int.mul_zero, Int.zero_sub, Int.mul_neg]

/-- The two terms combine to a single quadratic difference on h-perp.
Scaling the two rows separately avoids all divisions by g_t or g_v. -/
theorem four_schur (htu : t ≠ u) (hts : t ≠ s)
    (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t)
    (z : Fin n → Int) (hz : four A u s t v i (row A v) (row A t) z = 0) :
    let Gt := gNum A u s t i
    let Gv := gNum A u s v i
    let a := fun j => Gt * row A v j
    let b := fun j => Gv * row A t j
    Gt * schur A u s t i (row A v) z + Gv * schur A u s v i (row A t) z =
      -four A u s t v i (a-b) (a-b) z := by
  intro Gt Gv a b
  have hz' : four A u s v t i (row A t) (row A v) z = 0 := by
    rw [four_swap_rows, four_flip, hz]
  have left := four_term A u s t v i hvu hvs hvt z hz
  have right := four_term A u s v t i htu hts hvt.symm z hz'
  change Gt * schur A u s t i (row A v) z = -four A u s t v i a a z at left
  change Gv * schur A u s v i (row A t) z = -four A u s v t i b b z at right
  rw [four_swap_rows] at right
  rw [left, right, ← Int.sub_eq_add_neg]
  apply Cubic.cancel (fourForm A u s t v i) a b z
  change four A u s t v i a b z = 0
  unfold a b four
  unfold four at hz
  rw [tri_scale, tri_scale₂ _ _ _ _ _ _ _ ((range_nd n).erase i), hz,
    Int.mul_zero, Int.mul_zero]

/-- Three scalar cubic estimates suffice to bound the paired Schur terms. -/
theorem four_schur_bound (htu : t ≠ u) (hts : t ≠ s)
    (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t)
    (z : Fin n → Int) (hz : four A u s t v i (row A v) (row A t) z = 0) (B : Int) :
    let Gt := gNum A u s t i
    let Gv := gNum A u s v i
    let d := (fun j => Gt * row A v j) - (fun j => Gv * row A t j)
    let F := fourForm A u s t v i
    Cubic.bounded B (Cubic.cube F z) →
    Cubic.bounded B (Cubic.cube F (z+d)) →
    Cubic.bounded B (Cubic.cube F (z-d)) →
    Cubic.bounded (2*B) (3 * (Gt * schur A u s t i (row A v) z +
      Gv * schur A u s v i (row A t) z)) := by
  intro Gt Gv d F h₀ h₁ h₂
  have h := four_schur A u s t v i htu hts hvu hvs hvt z hz
  change Gt * schur A u s t i (row A v) z +
    Gv * schur A u s v i (row A t) z = -F.L d d z at h
  rw [h]
  have e := Cubic.polarization F z d
  unfold Cubic.bounded at *
  omega

end Minc.Kernel
