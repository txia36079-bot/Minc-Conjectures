import Coordinate

namespace Minc
variable {n k q : Nat} (A : Matrix n) (u s i : Fin n)

/-- Section 4. Multiply the averaged swap by the overlap numerator before
rearranging. This clears all denominators and also covers a zero overlap. -/
theorem tilt_swap (hm : LocalMinimum A k q) (hq : q * 2 ≤ k)
    (hus : u ≠ s) (hi : 0 < A u i) :
    let T := (overlapNum A u s : Int)
    let P := (per A : Int)
    let G := (minor A [u] [i] : Int)
    (k : Int) * tiltNum A u s i ≤ (T - P) * (T - (k : Int) * G) + 2 * G * T := by
  have h := Int.ofNat_le.mpr (averaged_swap A u s i hm hq hus hi)
  simp only [Int.natCast_mul, Int.natCast_add, show ((2 : Nat) : Int) = 2 from rfl] at h
  have e := Int.mul_le_mul_of_nonneg_left h (Int.ofNat_nonneg (overlapNum A u s))
  dsimp only [tiltNum]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_left_comm,
    Int.mul_comm] at e ⊢
  omega

end Minc
