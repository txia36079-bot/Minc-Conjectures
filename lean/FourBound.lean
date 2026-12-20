import TriBound
import FourSchur

namespace Minc.Kernel
open Stable Cubic
variable {n : Nat} (A : Matrix n) (u s t v i : Fin n)

theorem four_bound (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t)
    (a d z : Fin n → Int) (R S : Int) (ha : ∀ j, 0 ≤ a j)
    (hp : 0 < four A u s t v i a a a)
    (tests : let y := fun j => S*z j
             let e := fun j => R*d j
             let L := four A u s t v i
             ∀ w, w = y ∨ w = y+e ∨ w = y-e →
               bounded (L a a a) (L a a w) ∧ bounded (8*L a a a) (L a w w)) :
    bounded (4000*four A u s t v i a a a)
      (6*(R*R*S*four A u s t v i d d z)) := by
  let rs := ((rest u s).erase t).erase v
  let cs := (List.finRange n).erase i
  have hc := (range_nd n).erase i
  have hv := (List.mem_erase_of_ne hvt).mpr (rest_mem hvu hvs)
  have len : cs.length = rs.length + 3 := by
    unfold rs cs
    rw [List.length_erase_of_mem hv]
    have h := deletion_length u s t i hus htu hts
    have p := List.length_pos_of_mem hv
    omega
  have hr : v ∉ rs := ((rest_nodup u s).erase t).not_mem_erase
  let y := fun j => S*z j
  let e := fun j => R*d j
  let F := tri_as_form A rs cs hc
  have bound (w) (hw : w = y ∨ w = y+e ∨ w = y-e) :
      bounded (1000*F.L a a a) (cube F w) :=
    tri_bound A rs cs hc len v hr a w ha hp (tests w hw).1 (tests w hw).2
  have h₀ := bound y (.inl rfl)
  have h₁ := bound (y+e) (.inr (.inl rfl))
  have h₂ := bound (y-e) (.inr (.inr rfl))
  change bounded (4000*F.L a a a) (6*(R*R*S*tri A rs cs d d z))
  rw [← tri_homogeneous A rs cs R R S d d z hc]
  change bounded (4000*F.L a a a) (6*F.L e e y)
  rw [← polarization]
  unfold bounded at *
  omega
end Minc.Kernel
