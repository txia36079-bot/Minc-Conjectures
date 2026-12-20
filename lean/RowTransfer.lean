import BandBackground
import DirectionShift
import MixedDirection
import MoveFront

namespace Minc.Kernel
open Stable
variable {n : Nat} (A : Matrix n) (u s t : Fin n)

/-- The two kernels result from adjoining u and t respectively to the
same list of remaining rows. -/
theorem mixed_row_kernel (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (ha : 0 < H A u s (row A t) (row A t))
    (hg : 0 < H A t s (row A t) (row A t))
    (z : Fin n → Int) (hz : H A t s (row A t) z = 0) :
    H A u s (row A t) (row A t) * (-H A t s z z) ≤
      -(3 * H A t s (row A t) (row A t) * H A u s z z) := by
  let R := (rest u s).erase t
  let C := List.finRange n
  have hc := range_nd n
  have len : C.length = R.length + 3 := by
    have h := deletion_length u s t u hus htu hts
    rw [List.length_erase_of_mem (Laplace.member u)] at h
    have := List.length_pos_of_mem (Laplace.member u)
    unfold C R
    omega
  have same : R = (rest t s).erase u := by
    unfold R
    rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm,
      show rest t s = ((List.finRange n).erase t).erase s from (double_erase t s).symm,
      List.erase_comm s t, List.erase_comm u t, List.erase_comm u s]
  have ek (x y : Fin n → Int) : Hessian.form A (u::R) C x y = H A t s x y := by
    rw [same]
    exact Hessian.front A (rest t s) C u (rest_mem htu.symm hus) hc x y
  have eh (x y : Fin n → Int) : tri A R C (row A t) x y = H A u s x y := by
    rw [show row A t = (fun j => (A t j : Int)) from rfl, tri_contract A R C t x y hc]
    exact Hessian.front A (rest u s) C t (rest_mem htu hts) hc x y
  have h := mixed_direction A R C u hc len (row A t) z (fun j _ => Int.ofNat_nonneg _)
    (by rw [eh]; exact ha) (by rw [ek]; exact hg) (by rw [ek]; exact hz)
  simp only [ek, eh] at h
  exact h.2

/-- Transfer a Schur bound between the two background kernels with the
common pivot t, without dividing by either diagonal coefficient. -/
theorem row_transfer (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (ha : 0 < H A u s (row A t) (row A t))
    (hg : 0 < H A t s (row A t) (row A t)) (x : Fin n → Int) :
    H A u s (row A t) (row A t) * H A u s (row A t) (row A t) *
      Schur.M (background A t s) (row A t) x x ≤
    3 * H A t s (row A t) (row A t) * H A t s (row A t) (row A t) *
      Schur.M (background A u s) (row A t) x x := by
  let K := background A t s
  let B := background A u s
  let a := row A t
  let g := K.K a a
  let z := Schur.diff g (K.K a x) x a
  have h₁ : B.K a a * Schur.M K a x x ≤ -(3*B.K z z) :=
    Schur.direction_shift K B a ha hg (mixed_row_kernel A u s t hus htu hts ha hg) x
  have h₂ : B.K a a * (-B.K z z) ≤ g*g*Schur.M B a x x :=
    Schur.shifted_square B a x g (K.K a x)
  change B.K a a * B.K a a * Schur.M K a x x ≤ 3 * g * g * Schur.M B a x x
  rw [Int.mul_assoc (B.K a a), Int.mul_assoc 3 g g, Int.mul_assoc 3]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left h₁ (Int.le_of_lt ha))
  rw [← Int.mul_neg, Int.mul_left_comm _ 3]
  exact Int.mul_le_mul_of_nonneg_left h₂ (by decide)

end Minc.Kernel
