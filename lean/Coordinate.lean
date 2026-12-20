import OverlapBound
import SchurCS
import Denominators
namespace Minc
open Hessian
variable {n k q : Nat} (A : Matrix n) (u s i : Fin n)

def unitN (i j : Fin n) : Nat := if j = i then 1 else 0
def unitZ (i j : Fin n) : Int := unitN i j

private theorem vanish {α : Type} (l : List α) (f : α → Int)
    (h : ∀ a, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,List.sum_cons,h,ih]; rfl

theorem unit_diag (rs cs : List (Fin n)) :
    form A rs cs (unitZ i) (unitZ i) = 0 := by
  apply vanish
  intro j
  apply vanish
  intro l
  by_cases e : j = i
  · subst j; by_cases p : l = i
    · subst l; simp
    · simp [unitZ,unitN,p]
  · simp [unitZ,unitN,e]

theorem unit_first (hus : u ≠ s) :
    form A (((List.finRange n).erase u).erase s) (List.finRange n)
      (unitZ i) (fun j => (A s j : Int)) = (minor A [u] [i] : Int) := by
  unfold unitZ
  rw [form_first A u s hus (unitN i)]
  unfold Laplace.sum
  rw [Column.take_out _ i (Laplace.member i)]
  have z (l : List (Fin n)) (h : i ∉ l) :
      (l.map fun j => unitN i j * minor A [u] [j]).sum = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ne : a ≠ i := by intro e; subst a; simp at h
      rw [List.map_cons,List.sum_cons,ih (by simp at h; exact h.2)]
      simp [unitN,ne]
  rw [z _ (range_nd n).not_mem_erase]
  simp [unitN]

def tiltNum : Int := (per A : Int)*minor A [u] [i] -
  (overlapNum A u s : Int)*minor A [s] [i]

theorem tilt_bound (hus : u ≠ s) (hp : 0 < overlapNum A u s) :
    tiltNum A u s i * tiltNum A u s i ≤
      gapNum A u s * ((minor A [u] [i] : Int)*minor A [u] [i]) := by
  let C := List.finRange n
  let R := (C.erase u).erase s
  let B := asForm A R C
  let a := fun j => (A s j : Int)
  let x := fun j => (A u j : Int)
  let e := unitZ i
  have aa : B.K a a = (overlapNum A u s : Int) := form_overlap A u s hus
  have ax : B.K a x = (per A : Int) := (B.symm _ _).trans (form_per A u s hus)
  have ae : B.K a e = (minor A [u] [i] : Int) := (B.symm _ _).trans (unit_first A u s i hus)
  have ee : B.K e e = 0 := unit_diag A i R C
  have xx : B.K x x = (overlapNum A s u : Int) := by
    change form A ((C.erase u).erase s) C x x = _
    rw [List.erase_comm u s]
    exact form_overlap A s u hus.symm
  have xe : B.K x e = (minor A [s] [i] : Int) := by
    rw [B.symm]
    change form A ((C.erase u).erase s) C e x = _
    rw [List.erase_comm u s]
    exact unit_first A s u i hus.symm
  have ps (z : Fin n → Int) : 0 ≤ Schur.M B a z z := by
    have pos : 0 < B.K a a := aa.symm ▸ Int.ofNat_pos.mpr hp
    exact Int.sub_nonneg_of_le (Hessian.reverse A R C (range_nd n) (two_length u s hus) a z pos)
  have h := Schur.cauchy B a ps x e
  simp only [Schur.M,aa,ax,ae,ee,xx,xe,Int.mul_zero,Int.sub_zero] at h
  exact h
end Minc
