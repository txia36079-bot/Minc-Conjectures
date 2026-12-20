import TiltCap
import EntryScalar
import RowPoint
import TiltSwap
import SupportZero
namespace Minc
open Kernel
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}
theorem entry_bound (i : Fin n) (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n) (budget : q*3 ≤ k)
    (nn : 0 ≤ m) (width : 5000000000*m ≤ (per A : Int))
    (floor : (per A : Int)*per A ≤ (k:Int)*(m*m)) (band : InBand A m u s)
    (cell : (per A:Int)-m ≤ (k:Int)*minor A [u] [i] ∧ (k:Int)*minor A [u] [i] ≤ (per A:Int)+m)
    (hu : 0 < A u i) (hs : A s i = 0) :
    (per A:Int)*((minor A [u] [i]:Int)*A u i) ≤ 200*m*m ∧
    (per A:Int)*per A*A u i ≤ 400*(k:Int)*m*m := by
  have hus : u ≠ s := by intro h; subst s; omega
  have gap := hm.entry_lt_degree hk hn (by omega) u i
  have bd := band
  unfold InBand at bd
  have h := row_point hus i bands hm hk budget nn width (by omega) (by omega) floor band
  dsimp only at h
  rw [hs,Int.natCast_zero,Int.mul_zero,Int.sub_zero,Int.add_zero] at h
  have hp : 0 < (per A:Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have pk : 0 < (k:Int) := by omega
  have hc := Int.ofNat_pos.mpr (hm.minor_pos (by omega) hk u i)
  have e := tilt_cap (per A) k m (overlapNum A u s) (minor A [u] [i]) (tiltNum A u s i)
    hp pk (by omega) hc nn (by omega) floor (by omega) cell
    (tilt_swap A u s i hm (by omega) hus hu)
  exact entry_scalar _ _ _ _ _ _ hp pk hc nn (Int.ofNat_nonneg _) (by omega)
    (by rw [Int.mul_assoc]; omega) e h.1
end Minc
