import TiltSwap
namespace Minc
variable {n k q : Nat} (A : Matrix n) (u s i : Fin n)

/-- Nonnegative margin obtained when T is quantitatively between the two endpoints.
Units are P². Keeping the discretization penalty avoids hidden scale assumptions. -/
def margin (k : Nat) : Int :=
  let T := (overlapNum A u s : Int)
  let G := (minor A [u] [i] : Int)
  (T - per A) * ((k:Int)*G - T) - 2 * G * T

theorem gap_test (hm : LocalMinimum A k q) (hq : q*2 ≤ k) (hk : 2 ≤ k)
    (hus : u ≠ s) (hi : 0 < A u i) {L : Int} (hl : 0 ≤ L) (hmarg : L ≤ margin A u s i k) :
    let U := (k:Int) * minor A [u] [i]
    L*L ≤ gapNum A u s * (U*U) := by
  have h := tilt_swap A u s i hm hq hus hi
  have h1 : L ≤ -((k:Int)*tiltNum A u s i) := by
    dsimp only [margin] at hmarg
    dsimp only at h
    rw [Int.mul_sub] at hmarg h
    omega
  have h2 := Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 hl)
    (Int.mul_le_mul_of_nonneg_right h1 (Int.le_trans hl h1))
  have hp := Nat.lt_of_lt_of_le (show 0<k by omega) (hm.overlap_lower hq hk u s)
  have h3 := Int.mul_le_mul_of_nonneg_left (tilt_bound A u s i hus hp)
    (Int.mul_nonneg (Int.ofNat_nonneg k) (Int.ofNat_nonneg k))
  dsimp only
  apply Int.le_trans h2
  simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using h3
end Minc
