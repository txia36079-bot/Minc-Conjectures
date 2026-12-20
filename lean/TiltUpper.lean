import EnergyDelta
import PairUpper
import NearColumns
import ZeroCell

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u s i a : Fin n} {e r : Int}

private theorem tilt_scalar (P d k e r T F : Int)
    (pk : 0 ≤ k) (pp : 0 ≤ P) (pd : 0 ≤ d) (nn : 0 ≤ e)
    (width : 5000000000000*e ≤ P) (hd : d ≤ P+e)
    (swap : k^2*F ≤ 2*P + 200000*e)
    (err : -(2*r*(1000*e)) ≤ k*d*F-k*T)
    (small : 100000*k*r*e ≤ P^2) :
    4*k^2*T ≤ 9*P^2 := by
  have p := Int.mul_le_mul_of_nonneg_right width pp
  have q := Int.mul_le_mul_of_nonneg_right (show e ≤ P by omega) nn
  have x := Int.mul_le_mul_of_nonneg_left swap pd
  have y := Int.mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*P + 200000*e by omega)
  have z := Int.mul_le_mul_of_nonneg_left err pk
  rw [Int.mul_assoc 5000000000000,Int.mul_comm e P] at p
  rw [Int.add_mul,Int.mul_add P,Int.mul_add e,Int.mul_left_comm P 2,
    Int.mul_left_comm P 200000,Int.mul_left_comm e 2,Int.mul_left_comm e 200000,
    Int.mul_comm e P] at y
  rw [Int.mul_neg,Int.mul_sub,
    show k*(2*r*(1000*e)) = 2000*(k*r*e) by rw [show (2000:Int)=2*1000 by rfl]; ac_rfl,
    show k*(k*d*F) = d*(k^2*F) by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl,
    ← Int.mul_assoc k k T] at z
  rw [Int.mul_assoc 100000,Int.mul_assoc 100000] at small
  rw [Int.mul_assoc 4]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at small x z ⊢
  have p2 := Int.mul_nonneg pp pp
  omega

theorem tilt_upper (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (le : r ≤ e) (band : InBand A r u s) (hi : 0 < A u i) (ha : 0 < A s a)
    (small : 100000*(k:Int)*r*e ≤ (per A:Int)^2) :
    4*(k:Int)^2*(tiltNum A u s i-tiltNum A u s a) ≤ 9*(per A:Int)^2 := by
  have near := near_of_band hus hm hk budget nn width floor
    (by unfold InBand at band ⊢; omega)
  have swap := pair_upper hus hm hk hn budget nn width floor supp near hi ha
  have aux := zero_cell hm hk budget nn (by omega) floor supp
    (u := u) (t := s) (by unfold InBand at band ⊢; omega) ha
  have support := supp u i hi
  have ed := (energy_delta A u s i a k (1000*e) r (by omega) aux band).1
  have de : deltaNum A k u s i a =
      (k:Int)^2*(minorDiff A u s i-minorDiff A u s a) := by
    unfold deltaNum minorDiff
    dsimp only
    congr 1
    omega
  rw [de] at swap
  exact tilt_scalar _ _ _ _ _ _ _ (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
    (Int.ofNat_nonneg _) nn width (by unfold InBand at band; omega) swap ed small

end Minc
