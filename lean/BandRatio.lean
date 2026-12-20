import BandTransfer

namespace Minc.BandTriple
open Kernel
variable {n k q : Nat} {A : Matrix n} {u s t v : Fin n} {m : Int}

private theorem scalar_ratio (P m D G U V g h : Int)
    (hp : 0 < P) (hd : 0 < D) (hg : 0 ≤ G) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (width : 80*m ≤ P)
    (lo : -(20*m*(U*G)) ≤ P*(U*G-D*g))
    (hi : P*(V*G-D*h) ≤ 20*m*(V*G)) :
    g*V ≤ 3*h*U := by
  have l := Int.mul_le_mul_of_nonneg_right lo hv
  have r := Int.mul_le_mul_of_nonneg_right hi hu
  have e := Int.mul_le_mul_of_nonneg_right width
    (Int.mul_nonneg (Int.mul_nonneg hu hv) hg)
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hp hd)
  rw [Int.neg_mul,Int.mul_sub,Int.sub_mul] at l
  rw [Int.mul_sub,Int.sub_mul] at r
  rw [Int.mul_assoc 20,Int.mul_assoc 20] at l
  rw [Int.mul_assoc 20,Int.mul_assoc 20] at r
  rw [Int.mul_assoc 80] at e
  rw [Int.mul_assoc 3,Int.mul_left_comm _ 3]
  have L : -(20 * (m * (U * G * V))) ≤ P*(U*G*V)-P*D*(g*V) := by
    simpa only [Int.mul_assoc] using l
  have R : P*(U*G*V)-P*D*(h*U) ≤ 20 * (m * (U * G * V)) := by
    rw [show U*G*V = V*G*U by ac_rfl]
    simpa only [Int.mul_assoc] using r
  rw [show U*V*G = U*G*V by ac_rfl] at e
  have nonneg := Int.mul_nonneg (Int.le_of_lt hp) (Int.mul_nonneg (Int.mul_nonneg hu hg) hv)
  omega

theorem overlap_H (ht : BandTriple A k m u s t) :
    H A u s (row A s) (row A t) = (overlapNum A u t : Int) := by
  unfold H
  rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm,
    Hessian.form_symm]
  exact form_first A u s ht.us (A t)

theorem ratio (ht : BandTriple A k m u s t) (hv : BandTriple A k m u s v)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (width : 80*m ≤ (per A : Int)) (i : Fin n) :
    bilinear A u s t i (row A t) (row A t) * H A u s (row A s) (row A v) ≤
      3 * bilinear A u s v i (row A v) (row A v) * H A u s (row A s) (row A t) := by
  rw [ht.overlap_H,hv.overlap_H,← g_contract A u s t i ht.ut.symm ht.st.symm,
      ← g_contract A u s v i hv.ut.symm hv.st.symm]
  have hp : 0 < (per A : Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have hd : 0 < (overlapNum A u s : Int) := Int.ofNat_pos.mpr
    (Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower (by omega) hk u s))
  exact scalar_ratio _ _ _ _ _ _ _ _ hp hd (Int.ofNat_nonneg (minor A [u] [i]))
    (Int.ofNat_nonneg _) (Int.ofNat_nonneg _) width
    (ht.coordinate hm hk budget i).1 (hv.coordinate hm hk budget i).2

end Minc.BandTriple
