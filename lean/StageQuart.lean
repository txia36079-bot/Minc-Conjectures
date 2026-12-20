import StageContract
import StageLift
set_option exponentiation.threshold 1000
namespace Minc.Path.Stage
open Kernel Grid Stable

variable {n k q ℓ W N t : Nat} {A B : Matrix n} {U V : List (Fin n)}
    {e r T L c : Int} {a b j l : Fin n}
variable (s : Stage A B U V k q ℓ W N t e r T L c)
include s

private theorem quart_apply (ab : a ≠ b) (ja : j ≠ a) (jb : j ≠ b)
    (la : l ≠ a) (lb : l ≠ b) (lj : l ≠ j)
    (u v : Fin 4 → Fin n) :
    let R := fun i => radius U V e r (u i) (v i)
    let d := fun i => dir A (u i) (v i)
    let F := third B a b j
    let y := row B l
    ((per B:Int) ≤ 2*F y y y ∧ F y y y ≤ 2*(per B:Int)) →
    (∀ i, bounded (10^75*(per B:Int)*R i) (c*per A*F y y (d i))) →
    (∀ i g, bounded (10^75*(per B:Int)*R i*R g)
      ((c*per A)*(c*per A)*F y (d i) (d g))) →
    bounded (10^320*(per B:Int)*R 0*R 1*R 2*R 3)
      ((c*per A)^4*fourth B a b j l (d 0) (d 1) (d 2) (d 3)) := by
  intro R d F y base one pair
  obtain ⟨size,hr,hs⟩ := four_fresh a b j l ab ja jb la lb lj
  have eq (x v z) :
      quart B (((rest a b).erase j).erase l) (List.finRange n) y x v z = F x v z :=
    fourth_contract B a b j l la lb lj x v z
  rw [show (10:Int)^320 = 10^20*(10^75)^4 by decide +kernel]
  apply quart_mixed B _ _ (range_nd n) size l j hr hs y (fun _ => Int.ofNat_nonneg _)
    (per B) (c*per A) (10^75) d R s.pb (Int.mul_pos s.pc (Int.ofNat_pos.mpr s.cond.hp))
    (by decide) (fun _ => s.pr _ _)
  · rw [eq]; exact base.1
  · rw [eq]; exact base.2
  · intro i; rw [eq]; exact one i
  · intro i g; rw [eq]; exact pair i g

private def tuple (x y z w : Fin n) (i : Fin 4) :=
  if i=0 then x else if i=1 then y else if i=2 then z else w

theorem quart_indexed (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (hj : j ∈ U++V) (ja : j ≠ a) (jb : j ≠ b)
    (hl : l ∈ U++V) (la : l ≠ a) (lb : l ≠ b) (lj : l ≠ j)
    (u v : Fin 4 → Fin n) (hu : ∀ i, u i ∈ U++V) (hv : ∀ i, v i ∈ U++V) :
    let R := fun i => radius U V e r (u i) (v i)
    let d := fun i => dir A (u i) (v i)
    bounded (10^320*(per B:Int)*R 0*R 1*R 2*R 3)
      ((c*per A)^4*fourth B a b j l (d 0) (d 1) (d 2) (d 3)) :=
  s.quart_apply ab ja jb la lb lj u v
    (s.lift_base ha hb ab hj ja jb hl)
    (fun i => s.lift_one ha hb ab hj ja jb hl (hu i) (hv i))
    (fun i g => s.lift_pair ha hb ab hj ja jb hl (hu i) (hv i) (hu g) (hv g))

theorem quart_bound {i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄ : Fin n}
    (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (hj : j ∈ U++V) (ja : j ≠ a) (jb : j ≠ b)
    (hl : l ∈ U++V) (la : l ≠ a) (lb : l ≠ b) (lj : l ≠ j)
    (h₁ : i₁ ∈ U++V) (g₁ : j₁ ∈ U++V) (h₂ : i₂ ∈ U++V) (g₂ : j₂ ∈ U++V)
    (h₃ : i₃ ∈ U++V) (g₃ : j₃ ∈ U++V) (h₄ : i₄ ∈ U++V) (g₄ : j₄ ∈ U++V) :
    bounded (10^320*(per B:Int)*radius U V e r i₁ j₁*radius U V e r i₂ j₂*
      radius U V e r i₃ j₃*radius U V e r i₄ j₄)
      ((c*per A)^4*fourth B a b j l (dir A i₁ j₁) (dir A i₂ j₂)
        (dir A i₃ j₃) (dir A i₄ j₄)) :=
  s.quart_indexed ha hb ab hj ja jb hl la lb lj (tuple i₁ i₂ i₃ i₄) (tuple j₁ j₂ j₃ j₄)
    (by intro i; unfold tuple; repeat' first | assumption | split)
    (by intro i; unfold tuple; repeat' first | assumption | split)
end Minc.Path.Stage
