import NarrowReverse
import IntervalRows

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u v w : Fin n} {r h : Int}

/-- Reversing a band also covers identical rows, whose level is zero. -/
private theorem reverse_or_diag (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (rr : 0 ≤ r) (width : 10*r ≤ (per A:Int))
    (kr : (per A:Int) ≤ (k:Int)*r) (band : InBand A r v w) :
    InBand A (10*r) w v := by
  by_cases e : w = v
  · subst w
    unfold InBand
    rw [show overlapNum A v v = per A from (laplace_row A v).symm]
    omega
  exact narrow_reverse e hm hk budget rr width kr band

theorem reverse_shift (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (hr : 0 < r) (width : 100*r ≤ (per A:Int))
    (kr : (per A:Int) ≤ (k:Int)*r) (band : InBand A (2*r) u w)
    (sep : r ≤ -level A w u ∨ r ≤ level A w u) (_hh : 0 ≤ h) (tiny : 10*h ≤ r)
    (diff : -h ≤ (overlapNum A v w:Int)-overlapNum A u w ∧
      (overlapNum A v w:Int)-overlapNum A u w ≤ h) :
    v ≠ w ∧ InBand A (3*r) v w ∧ InBand A (30*r) w v := by
  have ne : v ≠ w := by
    intro e
    subst v
    rw [show overlapNum A w w = per A from (laplace_row A w).symm] at diff
    unfold level at sep
    omega
  have vw : InBand A (3*r) v w := by unfold InBand at band ⊢; omega
  refine ⟨ne,vw,?_⟩
  rw [show 30*r = 10*(3*r) by omega]
  exact narrow_reverse ne.symm hm hk budget (by omega) (by omega)
    (Int.le_trans kr (Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_nonneg k))) vw

theorem reverse_shift_wide (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (hr : 0 < r) (width : 310*r ≤ (per A:Int))
    (kr : (per A:Int) ≤ (k:Int)*r) (band : InBand A (30*r) u w)
    (_hh : 0 ≤ h) (tiny : 10*h ≤ r)
    (diff : -h ≤ (overlapNum A v w:Int)-overlapNum A u w ∧
      (overlapNum A v w:Int)-overlapNum A u w ≤ h) :
    InBand A (31*r) v w ∧ InBand A (310*r) w v := by
  have vw : InBand A (31*r) v w := by unfold InBand at band ⊢; omega
  refine ⟨vw,?_⟩
  rw [show 310*r = 10*(31*r) by omega]
  exact reverse_or_diag hm hk budget (by omega) (by omega)
    (Int.le_trans kr (Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_nonneg k))) vw

end Minc
