import UnitEstimate

namespace Minc
open Kernel
variable {n k q : Nat} {A : Matrix n} {u s : Fin n}

private theorem lower_cross (c d x : Int) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : (c*d-x)*(c*d-x) ≤ (c*c)*(d*d)) : x ≤ 2*c*d := by
  rw [show c*c*(d*d) = c*d*(c*d) by ac_rfl] at h
  have nn := Int.mul_nonneg hc hd
  apply Int.le_of_not_gt
  intro bad
  rw [Int.mul_assoc 2] at bad
  have lt : c*d < -(c*d-x) := by omega
  have a := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt lt) nn
  have b := Int.mul_lt_mul_of_pos_right lt (Int.lt_of_le_of_lt nn lt)
  rw [Int.neg_mul,Int.mul_neg (c*d-x),Int.neg_neg] at b
  omega

/-- Rough second-minor upper bound, without a small-band assumption. -/
theorem second_rough (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (i j : Fin n) :
    let d := (overlapNum A u s : Int)
    let c := (minor A [u] [i] : Int)
    let cj := (minor A [u] [j] : Int)
    let h := second A u s i j
    0 ≤ h ∧ d*h ≤ 2*c*cj := by
  constructor
  · unfold second
    split
    · exact Int.le_refl _
    · exact Int.ofNat_nonneg _
  have len : (List.finRange n).length = (rest u s).length + 2 := by
    rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm]
    exact two_length u s hus
  have ps (w) : 0 ≤ Schur.M (background A u s) (row A s) w w :=
    Int.sub_nonneg_of_le (Hessian.reverse A (rest u s) _ (range_nd n) len
      (row A s) w (background_positive A u s hm hk budget hus))
  have cs := Schur.cauchy _ _ ps (unitZ i) (unitZ j)
  rw [schur_ij A u s i j hus,schur_jj A u s i hus,schur_jj A u s j hus] at cs
  exact lower_cross _ _ _ (Int.ofNat_nonneg _) (Int.ofNat_nonneg _) cs

end Minc
