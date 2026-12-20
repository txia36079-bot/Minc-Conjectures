import LocalSecond
import Witness

namespace Minc
variable {n k q : Nat} {A : Matrix n} {e : Int} {u s j a : Fin n}

/-- Uniform swap bound on the union of the two row supports. -/
theorem pair_upper (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (near : ∀ j, 0 < A u j ∨ 0 < A s j → ColumnClose A e u s j)
    (hj : 0 < A u j) (ha : 0 < A s a) :
    deltaNum A k u s j a ≤ 2*(per A : Int) + 200000*e := by
  by_cases eq : j = a
  · subst a
    have z : deltaNum A k u s j j = 0 := by
      unfold deltaNum
      dsimp only
      rw [show (minor A [u] [j] : Int) - minor A [s] [j] - minor A [u] [j] +
          minor A [s] [j] = 0 by omega, Int.mul_zero]
    omega
  have sec := (local_second hus hm hk hn budget nn width floor supp
    (near j (.inl hj)) (near a (.inr ha)) (Ne.symm eq)).2
  simp only [Kernel.second, if_neg eq] at sec
  have swap := hm.delta_upper (by omega) hus eq hj ha
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_left_comm _ 2] at swap
  omega

end Minc
