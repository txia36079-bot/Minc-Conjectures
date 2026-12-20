import RawPoint
import RawRigidity

namespace Minc.Raw
open Kernel
variable {n k q : Nat} {A : Matrix n} {u s i a : Fin n} {e : Int}

def baseError (P k e l : Int) := allowance P k (1000*e) (80000*e) (2000*e) (2*l)

theorem scale_allowance (P k e l D : Int) :
    allowance P k (1000*e) (80000*D*e) (2000*D*e) (2*D*l) = D*baseError P k e l := by
  unfold baseError allowance
  simp only [Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

set_option maxHeartbeats 600000 in
theorem control (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (near : ∀ j, 0 < A u j ∨ 0 < A s j → ColumnClose A e u s j)
    (y : Fin n → Int) (l D E : Int) (hl : 0 ≤ l) (hd : 0 ≤ D)
    (err : baseError (per A) k e l ≤ (per A:Int)*E)
    (hy : M A u s y y ≤ (80000*D*e)*(80000*D*e))
    (hH : -(2000*D*e) ≤ H A u s (row A s) y ∧ H A u s (row A s) y ≤ 2000*D*e)
    (hi : ∀ j, -(2*D*l) ≤ y j ∧ y j ≤ 2*D*l) :
    Controlled A u s k y (D*E) := by
  intro j hj
  have b := raw_point hus hm hk hn budget nn width floor supp (near j hj) y
    (80000*D*e) (2000*D*e) (2*D*l)
    (Int.mul_nonneg (by omega) nn) (Int.mul_nonneg (by omega) nn)
    (Int.mul_nonneg (by omega) hl) hy hH (hi j)
  dsimp only at b
  rw [scale_allowance] at b
  have h := Int.mul_le_mul_of_nonneg_left err hd
  rw [Int.mul_left_comm] at h
  have hp : 0 < (per A:Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  constructor
  · apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_neg]
    omega
  · exact Int.le_of_mul_le_mul_left (Int.le_trans b.2 h) hp
end Minc.Raw
