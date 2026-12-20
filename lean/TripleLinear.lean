import TripleExpansion

namespace Minc

private theorem falling_three (k : Nat) (hk : 0 < k) :
    (Sampling.falling (3*k) 3 : Int) =
      3 * (k : Int) * ((3 * (k : Int) - 1) * (3 * (k : Int) - 2)) := by
  simp only [Sampling.falling, Nat.mul_one, Nat.sub_sub,
    Int.ofNat_sub (show 1 + 1 ≤ 3*k by omega), Int.ofNat_sub (show 1 ≤ 3*k by omega),
    Int.natCast_mul]
  rfl

private theorem linearize (k P T V : Int) (hk : 0 < k) (hp : 0 ≤ P)
    (h : P * (3*k * ((3*k - 1) * (3*k - 2))) ≤ (6*P + 3*T + V) * k^3) :
    k * (21*P - 3*T - V) ≤ 27*P := by
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hk hk)
  have nonneg := Int.mul_nonneg (Int.le_of_lt hk) hp
  simp only [show (27 : Int) = 21 + 6 by decide, show (21 : Int) = 6 + 6 + 6 + 3 by decide,
    show (6 : Int) = 3 + 3 by decide, show (3 : Int) = 2 + 1 by decide,
    show (2 : Int) = 1 + 1 by decide] at h ⊢
  simp only [Int.pow_succ,Int.pow_zero,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.one_mul,Int.mul_one,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at h nonneg ⊢
  omega

/-- Drop the nonnegative term 6P/k² from the finite-sampling inequality (5). -/
theorem LocalMinimum.triple_linear {n k q : Nat} {A : Matrix n} {u s t : Fin n}
    (hm : LocalMinimum A k q) (hk : 0 < k) (budget : q*3 ≤ k)
    (hus : u ≠ s) (hut : u ≠ t) (hst : s ≠ t) :
    let P := (per A : Int)
    let sumT := (overlapNum A u s : Int) + overlapNum A u t + overlapNum A s u +
      overlapNum A s t + overlapNum A t u + overlapNum A t s
    let sumV := (triple A u s t (A u) (A u) (A u) : Int) +
      triple A u s t (A s) (A s) (A s) + triple A u s t (A t) (A t) (A t)
    (k : Int) * (21 * P - 3 * sumT - sumV) ≤ 27 * P := by
  have e := Int.ofNat_le.mpr (hm.triple_lower hk budget hus hut hst)
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow,falling_three k hk] at e
  apply linearize _ _ _ _ (Int.ofNat_pos.mpr hk) (Int.ofNat_nonneg _)
  simpa only [Int.add_assoc] using e

end Minc
