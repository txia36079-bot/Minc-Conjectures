import GramColumn
import ColumnMass
import GapScale

namespace Minc.Raw
open Kernel
variable {n k q : Nat} {A : Matrix n} {e : Int} {u s i : Fin n}

/-- A local support witness controls the quadratic cost of a Gram column. -/
theorem column_cost (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (close : ColumnClose A e u s i) :
    M A u s (col A i) (col A i) ≤ 1600000000*(k:Int)*k*e*e := by
  obtain ⟨band,bands⟩ := local_bands hus hm hk budget nn width floor supp close
  have mass := column_mass hus hm hk budget nn width floor supp close
  have wide : (per A:Int)*per A ≤ (k:Int)*(1000*e*(1000*e)) :=
    Int.le_trans floor (Int.mul_le_mul_of_nonneg_left
      (Int.mul_self_le_mul_self nn (by omega)) (Int.ofNat_nonneg k))
  have gap : gapNum A u s ≤ 400*(1000*e)*(1000*e) := by
    have gs := gap_scale hm budget hus (by omega : 0 ≤ 1000*e) (by omega) wide band
    have sq := Int.mul_nonneg (show 0 ≤ 1000*e by omega) (show 0 ≤ 1000*e by omega)
    rw [show 3*(1000*e)*(3*(1000*e)) = 9*(1000*e*(1000*e)) by
      rw [show (9:Int) = 3*3 by decide]; ac_rfl] at gs
    rw [Int.mul_assoc 400]
    omega
  have h := gram_column i bands hm hk budget hus gap
  have sq := Int.mul_self_le_mul_self mass.1 mass.2
  have c : 0 ≤ 400*(1000*e)*(1000*e) :=
    Int.mul_nonneg (by omega) (by omega)
  have hp := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  apply Int.le_of_mul_le_mul_left _ (show 0 < (per A:Int)^2 from Int.pow_pos hp)
  apply Int.le_trans (Int.le_trans h (Int.mul_le_mul_of_nonneg_left sq c))
  have eq : 400*(1000*e)*(1000*e)*(2*(k:Int)*per A*(2*k*per A)) =
      (per A:Int)^2 * (1600000000*(k:Int)*k*e*e) := by
    rw [show (1600000000:Int) = 400*1000*1000*2*2 by decide]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    ac_rfl
  rw [eq]
  exact Int.le_refl _

end Minc.Raw
