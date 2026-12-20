import BaseAllowance
import ErrorChoice
import ProductBudget
import ControlledRigidity

namespace Minc
open Raw
variable {n k q : Nat} {A : Matrix n} {u s i : Fin n} {e r : Int}

theorem microscopic (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 < e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (cube : 10^50*(k:Int)*e^3 ≤ (per A:Int)^3)
    (fifth : 10^50*(k:Int)^2*e^5 ≤ (per A:Int)^5)
    (le : r ≤ e) (band : InBand A r u s)
    (small : 10^20*(k:Int)*r*e ≤ (per A:Int)^2)
    (hi : 2 ≤ A u i) (hs : A s i = 0) : False := by
  have hus : u ≠ s := by intro h; subst s; omega
  have hr : 0 ≤ r := by unfold InBand at band; omega
  have hp : 0 < (per A:Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have pk : 0 < (k:Int) := by omega
  have he := Int.le_of_lt nn
  obtain ⟨t,j,hmax⟩ := max_entry A i
  have hl := Int.ofNat_nonneg (A t j)
  have entry := support_entry hm hk hn budget he (by omega) floor supp t j
  have base := base_allowance (per A) k e (A t j) hp pk he hl entry
  obtain ⟨E,pe,err,size,cap⟩ := error_choice (per A) k e hp pk nn floor cube fifth
  have prod := product_budget (per A) k e r E hp pk he hr pe le small cube cap
  have tiny : 100000*(k:Int)*r*e ≤ (per A:Int)^2 := by
    apply Int.le_trans _ small
    exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_right (by decide) (Int.le_of_lt pk)) hr) he
  exact controlled_rigidity hus hm hk hn budget he width floor supp le band hi hs tiny
    (A t j) E hl (fun a b => Int.ofNat_le.mpr (hmax a b)) pe (Int.le_trans base err) size prod
end Minc
