import KernelTransfer
import SmallBand
namespace Minc.BandTriple
variable {n k q : Nat} {A : Matrix n} {u s t : Fin n} {m : Int}
open Kernel

theorem background_pos (h : BandTriple A k m u s t) (hm : LocalMinimum A k q)
    (hk : 2 ≤ k) (budget : q*3 ≤ k) :
    0 < H A u s (row A t) (row A t) := by
  unfold H
  rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm]
  rw [show row A t = (fun j => (A t j : Int)) from rfl, form_triple A u s t h.us (A t) (A t)]
  have b := h.b
  unfold InBand at b
  have width := h.width
  have nn := h.nonneg
  have pos : 0 < (overlapNum A u t : Int) := by omega
  have lt : 400*(m*m) < (per A:Int)*per A := by
    have n : 0 ≤ 20*m := by omega
    have e := Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt width) n)
      (Int.mul_lt_mul_of_pos_left width (by omega))
    simpa only [show (400:Int) = 20*20 by decide, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using e
  have v := h.relative hm hk budget
  unfold rowGap at v
  have g := Int.mul_lt_mul_of_pos_right lt (Int.mul_pos pos pos)
  by_cases z : triple A u s t (A t) (A t) (A t) = 0
  · rw [z,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at v
    exact False.elim ((Int.not_le_of_gt g) v)
  exact Int.ofNat_pos.mpr (Nat.pos_of_ne_zero z)

theorem transfer (h : BandTriple A k m u s t) (hm : LocalMinimum A k q)
    (hk : 2 ≤ k) (budget : q*3 ≤ k) (i : Fin n) (x : Fin n → Int) :
    let z := Schur.diff (bilinear A u s t i (row A t) (row A t))
      (bilinear A u s t i (row A t) x) x (row A t)
    H A u s (row A t) (row A t) * schur A u s t i x x ≤ -(3 * H A u s z z) :=
  shifted_kernel A u s t i h.us h.ut.symm h.st.symm (h.background_pos hm hk budget)
    (h.g_pos hm hk budget i) x
end Minc.BandTriple
