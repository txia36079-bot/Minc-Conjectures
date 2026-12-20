import RawCross
import RawConflict
import TiltUpper

namespace Minc.Raw
variable {n k q : Nat} {A : Matrix n} {u s i a : Fin n} {e r : Int}

def globalBudget (P k e r E F : Int) :=
  k^2*(k*k*r*r+(2*r+400000*e)*P*k)+k^2*(2*k*E)+2*k*F

def testBudget (k e : Int) := 6408000000*k*k*e*e

theorem budget_product (A : Matrix n) (u s : Fin n) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (hus : u ≠ s) (x y : Fin n → Int) (X Y : Int)
    (hx : cost A u s x x ≤ X) (hy : cost A u s y y ≤ Y) :
    128*cost A u s x x*cost A u s y y ≤ 128*X*Y := by
  exact Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left hx (by decide)) hy
    (cost_nonneg A u s hm hk budget hus y)
    (Int.mul_nonneg (by decide) (Int.le_trans (cost_nonneg A u s hm hk budget hus x) hx))
theorem budget_conflict (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (le : r ≤ e) (band : InBand A r u s)
    (hi : 2 ≤ A u i) (hs : A s i = 0)
    (ha : A u a < A s a) (small : 100000*(k:Int)*r*e ≤ (per A:Int)^2)
    (E F H : Int) (he : 0 ≤ E) (hf : 0 ≤ F) (hh : 0 ≤ H)
    (size : 16*E ≤ (per A:Int)^2) (cap : 16*(k:Int)*H ≤ (k:Int)^2*(per A:Int)^2)
    (product : 128*globalBudget (per A) k e r E F*testBudget k e ≤ ((k:Int)^2*(per A:Int)^2)^2)
    (hz : Controlled A u s k (rowDiff A u s) E)
    (hb : Controlled A u s k (gram A (rowDiff A u s)) F)
    (hv : Controlled A u s k (gram A (test i a)) H)
    (hv' : cost A u s (test i a) (test i a) ≤ testBudget k e) : False := by
  have hp : 0 < (per A:Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have bound := tilt_upper hus hm hk hn budget nn width floor supp le band
    (show 0 < A u i by omega) (show 0 < A s a by omega) small
  have dz := global_upper hus hm hk hn budget nn width floor supp le band E F he hf hz hb
  have cross := raw_cross hus hm hk budget (test i a) H
    (Int.le_trans (budget_product A u s hm hk budget hus _ _ _ _ dz hv') product) hh cap hv
  exact conflict hus hi hs ha (Int.pow_pos hp) bound E size hz cross.1
end Minc.Raw
