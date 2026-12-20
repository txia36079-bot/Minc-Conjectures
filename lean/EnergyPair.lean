import PairUpper
import RowDifference
import PairSum
import IntegerEnergy
import MeanEnergy

namespace Minc
open Average
variable {n k q : Nat} {A : Matrix n} {e : Int} {u s : Fin n}

def positiveMass (A : Matrix n) (u s : Fin n) :=
  total (List.finRange n) (fun j => max (rowDiff A u s j) 0)

def rowEnergy (A : Matrix n) (u s : Fin n) :=
  total (List.finRange n) (fun j => rowDiff A u s j * rowDiff A u s j)

theorem gap_decomposition (A : Matrix n) (u s : Fin n) :
    let d := (overlapNum A u s : Int)
    let P := (per A : Int)
    gapNum A u s = (d-P)*(d-P)+d*(2*P-d-overlapNum A s u) := by
  intro d P
  change P*P-d*overlapNum A s u = _
  rw [show (2:Int) = 1+1 from rfl]
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one,Int.mul_comm]
  omega

theorem energy_pair (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (near : ∀ j, 0 < A u j ∨ 0 < A s j → ColumnClose A e u s j) :
    (k:Int)^2*(2*(per A:Int)-overlapNum A u s-overlapNum A s u) ≤
      (2*(per A:Int)+200000*e)*positiveMass A u s := by
  rw [← rowDiff_dot,← Kernel.total_scale]
  apply pair_sum _ _ (fun j => (k:Int)^2*minorDiff A u s j) _ (rowDiff_sum A u s hm.1)
  intro j _ a _ hj ha
  unfold rowDiff at hj ha
  have p := pair_upper hus hm hk hn budget nn width floor supp near
    (show 0 < A u j by omega) (show 0 < A s a by omega)
  unfold deltaNum at p
  dsimp only at p
  rw [← Int.mul_sub]
  unfold minorDiff
  rw [show (minor A [u] [j]:Int) - minor A [s] [j] -
      (minor A [u] [a] - (minor A [s] [a]:Int)) =
      (minor A [u] [j]:Int)-minor A [s] [j]-minor A [u] [a]+minor A [s] [a] by omega]
  exact p
end Minc
