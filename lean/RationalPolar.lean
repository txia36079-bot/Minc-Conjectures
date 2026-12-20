import FourBound
import RationalTest
import RationalDirections

namespace Minc.Kernel
open Stable Cubic
variable {n : Nat} (A : Matrix n) (u s t v i : Fin n)

private theorem cancel_polar (D G V R S F B : Int) (hd : 0 < D)
    (hub : B ≤ G*G*(V*V))
    (p : bounded (4000*(D*D*D*B)) (6*(R*R*S*(D*D*F)))) :
    bounded (4000*D*(G*G)*(V*V)) (6*(R*R*S*(-F))) := by
  rw [show 4000*(D*D*D*B) = D*D*(4000*D*B) by ac_rfl,
      show 6*(R*R*S*(D*D*F)) = D*D*(6*(R*R*S*F)) by ac_rfl] at p
  have dd := Int.mul_pos hd hd
  have lo := p.1
  rw [← Int.mul_neg] at lo
  have a := Int.le_of_mul_le_mul_left lo dd
  have b := Int.le_of_mul_le_mul_left p.2 dd
  have c := Int.mul_le_mul_of_nonneg_left hub
    (Int.le_of_lt (Int.mul_pos (show (0 : Int) < 4000 by decide) hd))
  rw [Int.mul_neg,Int.mul_neg,Int.mul_assoc (4000*D)]
  unfold bounded
  omega

private theorem scale_polar (a d z : Fin n → Int) (D G V R S : Int) (hd : 0 < D)
    (hub : four A u s t v i a a a ≤ G*G*(V*V))
    (p : let L := four A u s t v i
         let a' := fun j => D*a j
         let d' := fun j => D*d j
         bounded (4000*L a' a' a') (6*(R*R*S*L d' d' z))) :
    bounded (4000*D*(G*G)*(V*V)) (6*(R*R*S*(-four A u s t v i d d z))) := by
  apply cancel_polar _ _ _ _ _ _ _ hd hub
  dsimp only [four] at p ⊢
  rw [tri_homogeneous A _ _ D D D a a a ((range_nd n).erase i),
    tri_scale A _ _ D d,tri_scale₂ A _ _ D d d z ((range_nd n).erase i),
    ← Int.mul_assoc D D] at p
  exact p


/-- Polarization estimate for the two ordered Schur terms. -/
theorem pair_polar_scaled (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t)
    (z : Fin n → Int) (R S D : Int)
    (ht : 0 < gNum A u s t i) (hv : 0 < gNum A u s v i)
    (hD : 0 < D)
    (close : 16 * schur A u s t i (row A v) (row A v) ≤ gNum A u s v i * gNum A u s v i)
    (hz : four A u s t v i (row A v) (row A t) z = 0)
    (hS : S*S*schur A u s t i z z ≤
      D*D*(gNum A u s t i * gNum A u s t i * (gNum A u s v i * gNum A u s v i)))
    (hR : R*R*schur A u s t i (row A v) (row A v) ≤ gNum A u s v i * gNum A u s v i) :
    let Gt := gNum A u s t i
    let Gv := gNum A u s v i
    bounded (4000*D*(Gt*Gt)*(Gv*Gv))
      (6*(R*R*S*(Gt*schur A u s t i (row A v) z + Gv*schur A u s v i (row A t) z))) := by
  intro Gt Gv
  have tests := four_directions_scaled A u s t v i hus htu hts hvu hvs hvt z R S D ht hv hD hz hS hR
  let a := normRow A u s t v i
  let d := a - normRow A u s v t i
  let ad := fun j => D*a j
  let dd := fun j => D*d j
  let y := fun j => S*z j
  let e := fun j => R*dd j
  let L := four A u s t v i
  have htst (w : Fin n → Int) (hw : w = y ∨ w = y+e ∨ w = y-e) :=
    four_test_scaled A u s t v i hus htu hts hvu hvs hvt ht hv close D hD w
      (tests w hw).1 (tests w hw).2
  have ha (j : Fin n) : 0 ≤ ad j := Int.mul_nonneg (Int.le_of_lt hD)
    (Int.mul_nonneg (Int.le_of_lt ht) (Int.ofNat_nonneg _))
  have p := four_bound A u s t v i hus htu hts hvu hvs hvt ad dd z R S ha
    (htst y (Or.inl rfl)).1 (fun w hw => (htst w hw).2)
  have ub : L a a a ≤ Gt*Gt*(Gv*Gv) := by
    unfold L a
    rw [four_aaa A u s t v i htu hts hvu hvs hvt]
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt (Int.mul_pos ht ht))
    exact Int.sub_le_self _ (schur_nonneg A u s t i hus htu hts (row A v))
  have eq : Gt*schur A u s t i (row A v) z + Gv*schur A u s v i (row A t) z =
      -L d d z := four_schur A u s t v i htu hts hvu hvs hvt z hz
  rw [eq]
  exact scale_polar A u s t v i a d z D Gt Gv R S hD ub p

end Minc.Kernel
