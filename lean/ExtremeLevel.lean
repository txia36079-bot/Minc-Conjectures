import Extremes
import OverlapBound

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u i : Fin n} {b : Int}

private theorem reciprocal_drop (P b d f : Int) (hp : 0 < P) (hb : 0 < b)
    (hf : 0 ≤ f) (rise : b ≤ 2*(d-P)) (gap : 0 ≤ P*P-d*f) :
    min b P ≤ 4*(P-f) := by
  by_cases low : 2*f ≤ P
  · omega
  have l := Int.mul_le_mul_of_nonneg_right rise hf
  have r := Int.mul_le_mul_of_nonneg_right (show P ≤ 2*f by omega) (Int.le_of_lt hb)
  rw [Int.mul_assoc 2,Int.sub_mul] at l
  rw [Int.mul_assoc 2,Int.mul_comm f b] at r
  apply Int.le_trans (Int.min_le_left _ _)
  apply Int.le_of_mul_le_mul_left _ hp
  rw [Int.mul_left_comm P 4,Int.mul_sub]
  omega

/-- The sign of the support deviation determines which side of the
reference overlap level must be reached by some other row. -/
theorem extreme_level (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 8 ≤ k) (hi : 0 < A u i) (hb : 0 < b)
    (scale : 16*(per A:Int) ≤ (k:Int)*b)
    (cell : (k:Int)*minor A [u] [i] = (per A:Int)+b ∨
            (k:Int)*minor A [u] [i] = (per A:Int)-b) :
    let P := (per A:Int)
    ((k:Int)*minor A [u] [i] = P+b ∧ ∃ s, min b P ≤ 4*(P-(overlapNum A s u:Int))) ∨
    ((k:Int)*minor A [u] [i] = P-b ∧ ∃ s, min b P ≤ 4*((overlapNum A s u:Int)-P)) := by
  intro P
  have hp : 0 < P := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have kp : 0 < (k:Int) := by omega
  rcases cell with pos | neg
  · have gt : per A < k*minor A [u] [i] := by
      apply Int.ofNat_lt.mp
      rw [Int.natCast_mul,pos]
      omega
    obtain ⟨s,hs,rise⟩ := hm.high_end hq (by omega) hi gt
    refine Or.inl ⟨pos,s,?_⟩
    apply reciprocal_drop P b (overlapNum A u s) (overlapNum A s u) hp hb
      (Int.ofNat_nonneg _) _ (gap_nonneg A u s hs.symm)
    have h := Int.ofNat_le.mpr rise
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,
      Int.ofNat_sub (show 2 ≤ k by omega), Int.ofNat_sub (Nat.le_of_lt gt),
      Int.natCast_mul,pos,show (per A:Int)+b-(per A:Int) = b by omega,Int.natCast_add,
      Int.natCast_mul,Int.natCast_mul,Int.sub_mul] at h
    have small := Int.mul_le_mul_of_nonneg_right (show (8:Int) ≤ k by omega) (Int.le_of_lt hb)
    apply Int.le_of_mul_le_mul_left _ kp
    rw [Int.mul_left_comm _ 2,Int.mul_sub]
    unfold P
    omega
  · have lt : k*minor A [u] [i] < per A := by
      apply Int.ofNat_lt.mp
      rw [Int.natCast_mul,neg]
      omega
    obtain ⟨s,_,rise⟩ := hm.low_end hq (by omega) hi lt
    refine Or.inr ⟨neg,s,?_⟩
    have h := Int.ofNat_le.mpr rise
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.ofNat_sub (Nat.le_of_lt lt),
      Int.natCast_mul,neg,show (per A:Int)-((per A:Int)-b) = b by omega,
      Int.natCast_add,Int.natCast_mul,Int.natCast_mul] at h
    apply Int.le_trans (Int.min_le_left _ _)
    apply Int.le_of_mul_le_mul_left _ kp
    rw [Int.mul_left_comm _ 4,Int.mul_sub]
    unfold P
    omega

end Minc
