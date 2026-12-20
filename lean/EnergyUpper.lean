import EnergyPair
import RowMass
import EnergyScale
import NearColumns

namespace Minc
variable {n k q : Nat} {A : Matrix n} {e r : Int} {u s : Fin n}

theorem energy_upper (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (le : r ≤ e) (band : InBand A r u s) :
    let P := (per A:Int)
    (k:Int)^2*gapNum A u s ≤ 2*P*P*positiveMass A u s +
      (k:Int)*k*r*r+(2*r+400000*e)*P*k := by
  have small : InBand A e u s := by unfold InBand at *; omega
  have near := near_of_band hus hm hk budget nn width floor small
  have pair := energy_pair hus hm hk hn budget nn width floor supp near
  have ht := row_mass A u s hm.1
  have hp : 0 < (per A:Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have hd : 0 < (overlapNum A u s:Int) := by unfold InBand at band; omega
  exact energy_scale _ _ _ _ _ _ _ _ hp hd (by omega) nn (by unfold InBand at band; omega)
    ht.1 ht.2 band (gap_decomposition A u s) pair (by unfold InBand at band; omega)

theorem energy_excess (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (le : r ≤ e) (band : InBand A r u s) :
    let P := (per A:Int)
    (k:Int)^2*gapNum A u s - P*P*rowEnergy A u s ≤
      (k:Int)*k*r*r+(2*r+400000*e)*P*k := by
  intro P
  have upper := energy_upper hus hm hk hn budget nn width floor supp le band
  have h : 2*positiveMass A u s ≤ rowEnergy A u s :=
    integer_energy _ _ (rowDiff_sum A u s hm.1)
  have hp := Int.ofNat_nonneg (per A)
  have l := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hp hp)
  rw [show (per A:Int)*per A*(2*positiveMass A u s) =
    2*(per A:Int)*per A*positiveMass A u s by ac_rfl] at l
  unfold P
  omega
end Minc
