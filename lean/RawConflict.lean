import RawGlobal
import RawDifference

namespace Minc.Raw
variable {n k : Nat} {A : Matrix n} {u s i a : Fin n}

theorem conflict (hus : u ≠ s) (hi : 2 ≤ A u i) (hs : A s i = 0)
    (ha : A u a < A s a) (hp : 0 < (per A:Int)^2)
    (bound : 4*(k:Int)^2*(tiltNum A u s i - tiltNum A u s a) ≤ 9*(per A:Int)^2)
    (E : Int) (size : 16*E ≤ (per A:Int)^2) (hz : Controlled A u s k (rowDiff A u s) E)
    (cross : -((per A:Int)^2) ≤ 4*M A u s (gram A (test i a)) (rowDiff A u s)) :
    False := by
  have ri := hz i (.inl (by omega))
  have ra := hz a (.inr (by omega))
  have diff := residual_diff A u s k i a hus
  dsimp only at diff
  have dz : 3 ≤ rowDiff A u s i - rowDiff A u s a := by unfold rowDiff; omega
  have lb := Int.mul_le_mul_of_nonneg_left dz (Int.le_of_lt hp)
  rw [Int.mul_comm _ 3] at lb
  rw [Int.mul_assoc 4] at bound
  omega
end Minc.Raw
