import FourDirections
import FourTest
import FourBound

namespace Minc.Kernel
open Stable Cubic
variable {n : Nat} (A : Matrix n) (u s t v i : Fin n)

/-- Polarization estimate for the two ordered Schur terms. -/
theorem pair_polar (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t)
    (z : Fin n → Int) (R S : Int)
    (ht : 0 < gNum A u s t i) (hv : 0 < gNum A u s v i)
    (close : 16 * schur A u s t i (row A v) (row A v) ≤ gNum A u s v i * gNum A u s v i)
    (hz : four A u s t v i (row A v) (row A t) z = 0)
    (hS : S*S*schur A u s t i z z ≤
      gNum A u s t i * gNum A u s t i * (gNum A u s v i * gNum A u s v i))
    (hR : R*R*schur A u s t i (row A v) (row A v) ≤ gNum A u s v i * gNum A u s v i) :
    let Gt := gNum A u s t i
    let Gv := gNum A u s v i
    bounded (4000*(Gt*Gt)*(Gv*Gv))
      (6*(R*R*S*(Gt*schur A u s t i (row A v) z + Gv*schur A u s v i (row A t) z))) := by
  intro Gt Gv
  have tests := four_directions A u s t v i hus htu hts hvu hvs hvt z R S ht hv hz hS hR
  let a := normRow A u s t v i
  let d := a - normRow A u s v t i
  let y := fun j => S*z j
  let e := fun j => R*d j
  let L := four A u s t v i
  have htst (w : Fin n → Int) (hw : w = y ∨ w = y+e ∨ w = y-e) :=
    four_test A u s t v i hus htu hts hvu hvs hvt ht hv close w
      (tests w hw).1 (tests w hw).2
  have ha (j : Fin n) : 0 ≤ a j := Int.mul_nonneg (Int.le_of_lt ht) (Int.ofNat_nonneg _)
  have p := four_bound A u s t v i hus htu hts hvu hvs hvt a d z R S ha
    (htst y (Or.inl rfl)).1 (fun w hw => (htst w hw).2)
  have ub : L a a a ≤ Gt*Gt*(Gv*Gv) := by
    unfold L a
    rw [four_aaa A u s t v i htu hts hvu hvs hvt]
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt (Int.mul_pos ht ht))
    exact Int.sub_le_self _ (schur_nonneg A u s t i hus htu hts (row A v))
  have eq : Gt*schur A u s t i (row A v) z + Gv*schur A u s v i (row A t) z =
      -L d d z := four_schur A u s t v i htu hts hvu hvs hvt z hz
  rw [eq,Int.mul_neg,Int.mul_neg,Int.mul_assoc 4000]
  change bounded (4000*L a a a) (6*(R*R*S*L d d z)) at p
  unfold bounded at p ⊢
  omega

end Minc.Kernel
