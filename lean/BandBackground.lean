import BandRatio

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u s t : Fin n} {m : Int}

namespace Kernel

def background (A : Matrix n) (u s : Fin n) : Schur.Form (Fin n) :=
  Hessian.asForm A (rest u s) (List.finRange n)

theorem background_eval (x y : Fin n → Int) :
    (background A u s).K x y = H A u s x y := rfl

end Kernel

namespace BandTriple
open Kernel

theorem background_diag (ht : BandTriple A k m u s t) :
    H A u s (row A s) (row A s) = (overlapNum A u s : Int) := by
  unfold H
  rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm]
  exact form_overlap A u s ht.us

theorem background_triple (ht : BandTriple A k m u s t) :
    H A u s (row A t) (row A t) = (triple A u s t (A t) (A t) (A t) : Int) := by
  unfold H
  rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm]
  exact form_triple A u s t ht.us (A t) (A t)

theorem background_psd (ht : BandTriple A k m u s t) (hm : LocalMinimum A k q)
    (hk : 2 ≤ k) (budget : q*3 ≤ k) (x : Fin n → Int) :
    0 ≤ Schur.M (background A u s) (row A s) x x := by
  have pos : 0 < H A u s (row A s) (row A s) := by
    rw [ht.background_diag]
    exact Int.ofNat_pos.mpr (Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower (by omega) hk u s))
  have len : (List.finRange n).length = (rest u s).length + 2 := by
    rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm]
    exact two_length u s ht.us
  exact Int.sub_nonneg_of_le
    (Hessian.reverse A (rest u s) (List.finRange n) (range_nd n) len (row A s) x pos)

theorem background_error (ht : BandTriple A k m u s t) (hm : LocalMinimum A k q)
    (hk : 2 ≤ k) (budget : q*3 ≤ k) :
    (per A : Int) * per A * Schur.M (background A u s) (row A s) (row A t) (row A t) ≤
      400*(m*m)*(H A u s (row A s) (row A t) * H A u s (row A s) (row A t)) := by
  simp only [Schur.M,background_eval,ht.background_diag,ht.background_triple,ht.overlap_H]
  exact ht.relative hm hk budget

private theorem scalar_lower (P m D U V : Int) (hp : 0 < P) (hm : 0 ≤ m)
    (width : 80*m ≤ P) (hu : 0 ≤ U)
    (err : P*P*(U*U-D*V) ≤ 400*(m*m)*(U*U)) : U*U ≤ 2*D*V := by
  have ww := Int.mul_le_mul width width (by omega) (Int.le_of_lt hp)
  rw [show 80*m*(80*m) = 6400*(m*m) by
    rw [show (6400:Int) = 80*80 by decide]; ac_rfl] at ww
  have mm := Int.mul_nonneg hm hm
  have lo : 2 * (400*(m*m)) ≤ P*P := by omega
  have lo' := Int.mul_le_mul_of_nonneg_right lo (Int.mul_nonneg hu hu)
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hp hp)
  rw [Int.mul_sub] at err
  rw [Int.mul_assoc 2] at lo'
  rw [Int.mul_assoc 2,Int.mul_left_comm (P*P) 2]
  omega

theorem background_lower (ht : BandTriple A k m u s t) (hm : LocalMinimum A k q)
    (hk : 2 ≤ k) (budget : q*3 ≤ k) (width : 80*m ≤ (per A : Int)) :
    H A u s (row A s) (row A t) * H A u s (row A s) (row A t) ≤
      2 * H A u s (row A s) (row A s) * H A u s (row A t) (row A t) := by
  have pos : 0 < (per A : Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have nn : 0 ≤ H A u s (row A s) (row A t) := by
    rw [ht.overlap_H]; exact Int.ofNat_nonneg _
  exact scalar_lower _ _ _ _ _ pos ht.nonneg width nn (ht.background_error hm hk budget)

end BandTriple
end Minc
