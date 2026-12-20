import LocalEntry
import SharedBand
import ChainBand

namespace Minc
open Kernel
variable {n k q : Nat} {A : Matrix n} {e : Int}

theorem support_entry (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (u i : Fin n) :
    (per A:Int)*per A*A u i ≤ 400*(k:Int)*(100*e)*(100*e) := by
  have wide : (per A:Int)*per A ≤ (k:Int)*((100*e)*(100*e)) := by
    have le : e ≤ 100*e := by omega
    exact Int.le_trans floor (Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul le le nn (by omega)) (Int.ofNat_nonneg _))
  by_cases large : 2 ≤ A u i
  · obtain ⟨s,t,j,hs,ht,hsj,htj⟩ := hm.near_zero hk hn (by omega) large
    have hu : 0 < A u i := by omega
    have hus : u ≠ s := by intro eq; subst s; omega
    have close (v w : Fin n) (hv : v = s ∨ 0 < A v i) (hw : w = s ∨ 0 < A w i) :
        InBand A (100*e) v w := by
      apply chain_band hm hk budget nn (by omega) floor (t := t)
      · rcases hv with rfl | h
        · exact shared_band hm hk budget nn (by omega) floor supp hsj htj
        · exact shared_band hm hk budget nn (by omega) floor supp h ht
      · rcases hw with rfl | h
        · exact shared_band hm hk budget nn (by omega) floor supp htj hsj
        · exact shared_band hm hk budget nn (by omega) floor supp ht h
    have bands (v) (hv : v ∈ rest u s) (h : 0 < A v i) : BandTriple A k (100*e) u s v := by
      have ne : v ≠ u ∧ v ≠ s := by simpa [rest,Laplace.member] using hv
      have hp : 0 < (per A:Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
      exact ⟨hus,ne.1.symm,ne.2.symm,by omega,wide,
        close u s (.inr hu) (.inl rfl),close u v (.inr hu) (.inr h),
        close s u (.inl rfl) (.inr hu),close s v (.inl rfl) (.inr h),
        close v u (.inr h) (.inr hu),close v s (.inr h) (.inl rfl)⟩
    exact (entry_bound i bands hm hk hn budget (by omega) (by omega) wide
      (close u s (.inr hu) (.inl rfl)) (by have := supp u i hu; omega) hu hs).2
  · have h := Int.mul_le_mul_of_nonneg_left (show (A u i:Int) ≤ 1 by omega)
      (Int.mul_nonneg (Int.ofNat_nonneg (per A)) (Int.ofNat_nonneg (per A)))
    rw [Int.mul_one] at h
    rw [Int.mul_assoc 400,Int.mul_assoc 400,Int.mul_assoc (k:Int)]
    have p := Int.mul_nonneg (Int.ofNat_nonneg (per A)) (Int.ofNat_nonneg (per A))
    omega
end Minc

namespace Minc
variable {n k q : Nat} {A : Matrix n} {e : Int}

theorem support_gap (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (u s i : Fin n) : A u i + A s i < k := by
  have hu := support_entry hm hk hn budget nn width floor supp u i
  have hs := support_entry hm hk hn budget nn width floor supp s i
  let P := (per A:Int)
  have hp : 0 < P := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have small : 3000*e < P := by unfold P at *; omega
  have sq := Int.mul_lt_mul_of_pos_left small hp
  have le := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt small) (show 0 ≤ 3000*e by omega)
  have lt : 800*(100*e)*(100*e) < P*P := by
    rw [show 800*(100*e)*(100*e) = 8000000*(e*e) by
      rw [show (8000000:Int)=800*100*100 by decide]; ac_rfl]
    rw [show 3000*e*(3000*e)=9000000*(e*e) by
      rw [show (9000000:Int)=3000*3000 by decide]; ac_rfl] at le
    have := Int.mul_nonneg nn nn
    omega
  have h := Int.mul_lt_mul_of_pos_right lt (show 0 < (k:Int) by omega)
  rw [show 800*(100*e)*(100*e)*k = 2*(400*(k:Int)*(100*e)*(100*e)) by
    rw [show (800:Int)=2*400 by decide]; ac_rfl] at h
  have sum : (A u i:Int) + A s i < k := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (Int.mul_pos hp hp))
    rw [Int.mul_add]
    unfold P at *
    omega
  omega
end Minc
