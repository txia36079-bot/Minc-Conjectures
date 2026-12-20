import MoveFront
import MixedDirection
import UnitContract
import DirectionShift

namespace Minc.Kernel
open Stable
variable {n : Nat} (A : Matrix n) (u s t i : Fin n)

def H (x y : Fin n → Int) := Hessian.form A (rest u s) (List.finRange n) x y

theorem mixed_kernel (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (ha : 0 < H A u s (row A t) (row A t))
    (hg : 0 < bilinear A u s t i (row A t) (row A t))
    (z : Fin n → Int) (hz : bilinear A u s t i (row A t) z = 0) :
    H A u s (row A t) (row A t) * (-bilinear A u s t i z z) ≤
      -(3 * bilinear A u s t i (row A t) (row A t) * H A u s z z) := by
  let B : Matrix n := fun r => if r = t then unitN i else A r
  let R := (rest u s).erase t
  let C := List.finRange n
  have hc := range_nd n
  have len : C.length = R.length + 3 := by
    have e := deletion_length u s t i hus htu hts
    rw [List.length_erase_of_mem (Laplace.member i)] at e
    have p := List.length_pos_of_mem (Laplace.member i)
    unfold C R
    omega
  have same (r) (hr : r ∈ R) : B r = A r := by
    have ne : r ≠ t := fun e => (rest_nodup u s).not_mem_erase (e ▸ hr)
    simp [B,ne]
  have eq (x y z : Fin n → Int) : tri B R C x y z = tri A R C x y z := by
    simp only [tri_form,Hessian.replace_matrix A B R _ same]
  have ek (x y : Fin n → Int) : Hessian.form B (t::R) C x y = bilinear A u s t i x y := by
    rw [← tri_contract B R C t x y hc,eq,show B t = unitN i by simp [B]]
    exact tri_unit_kernel A u s t i x y
  have eh (x y : Fin n → Int) : tri B R C (row A t) x y = H A u s x y := by
    rw [eq,show row A t = (fun j => (A t j : Int)) from rfl,tri_contract A R C t x y hc]
    exact Hessian.front A _ C t (rest_mem htu hts) hc x y
  have v := mixed_direction B R C t hc len (row A t) z (fun j _ => Int.ofNat_nonneg _)
    (by rw [eh]; exact ha) (by rw [ek]; exact hg) (by rw [ek]; exact hz)
  simp only [ek,eh] at v
  exact v.2

theorem shifted_kernel (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (ha : 0 < H A u s (row A t) (row A t))
    (hg : 0 < bilinear A u s t i (row A t) (row A t)) (x : Fin n → Int) :
    let z := Schur.diff (bilinear A u s t i (row A t) (row A t))
      (bilinear A u s t i (row A t) x) x (row A t)
    H A u s (row A t) (row A t) * schur A u s t i x x ≤ -(3 * H A u s z z) :=
  Schur.shift_bound (form A u s t i) (H A u s) (row A t) hg
    (mixed_kernel A u s t i hus htu hts ha hg) x
end Minc.Kernel
