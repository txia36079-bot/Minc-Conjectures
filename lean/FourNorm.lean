import FourSchur

namespace Minc.Kernel
open Stable
variable {n : Nat} (A : Matrix n) (u s t v i : Fin n)


def normRow (j : Fin n) : Int := gNum A u s t i * row A v j

theorem four_norm_first (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t)
    (x y : Fin n → Int) :
    four A u s t v i (normRow A u s t v i) x y =
      gNum A u s t i * bilinear A u s t i x y := by
  rw [← four_contract A u s t v i hvu hvs hvt]
  exact tri_scale A _ _ _ (row A v) x y

theorem four_cross_g (htu : t ≠ u) (hts : t ≠ s)
    (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t) :
    bilinear A u s t i (row A t) (row A v) = gNum A u s v i := by
  rw [← four_contract A u s t v i hvu hvs hvt, four_flip,
    four_contract' A u s t v i htu hts hvt]
  rfl

theorem four_aaa (htu : t ≠ u) (hts : t ≠ s)
    (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t) :
    four A u s t v i (normRow A u s t v i) (normRow A u s t v i) (normRow A u s t v i) =
    gNum A u s t i * gNum A u s t i *
      (gNum A u s v i * gNum A u s v i - schur A u s t i (row A v) (row A v)) := by
  have eq : gNum A u s v i * gNum A u s v i - schur A u s t i (row A v) (row A v) =
      gNum A u s t i * bilinear A u s t i (row A v) (row A v) := by
    simp only [schur, Schur.M, form, four_cross_g A u s t v i htu hts hvu hvs hvt]
    unfold gNum
    omega
  rw [eq, ← four_contract A u s t v i hvu hvs hvt]
  unfold four normRow
  rw [tri_homogeneous _ _ _ _ _ _ _ _ _ ((range_nd n).erase i), Int.mul_assoc]

theorem four_aaw (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t) (w : Fin n → Int)
    (hw : four A u s t v i (row A v) (row A t) w = 0) :
    four A u s t v i (normRow A u s t v i) (normRow A u s t v i) w =
      -gNum A u s t i * schur A u s t i (row A v) w := by
  rw [Int.neg_mul, four_term A u s t v i hvu hvs hvt w hw, Int.neg_neg]
  rfl

theorem four_aww (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t) (w : Fin n → Int)
    (hw : four A u s t v i (row A v) (row A t) w = 0) :
    four A u s t v i (normRow A u s t v i) w w = -schur A u s t i w w := by
  rw [four_contract A u s t v i hvu hvs hvt] at hw
  rw [four_norm_first A u s t v i hvu hvs hvt]
  simp only [schur, Schur.M, form, hw, Int.mul_zero, Int.zero_sub, Int.neg_neg, gNum]

end Minc.Kernel
