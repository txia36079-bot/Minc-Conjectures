import RawCost
import RawGlobal

namespace Minc.Raw

private theorem square_upper (x r : Int) (hr : 0 ≤ r) (h : x*x ≤ r*r) : x ≤ r := by
  apply Int.le_of_not_gt
  intro gt
  have a := Int.mul_lt_mul_of_pos_left gt (Int.lt_of_le_of_lt hr gt)
  have b := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt gt) hr
  omega

private theorem eighth (x a b r : Int) (hr : 0 ≤ r)
    (cs : x*x ≤ 2*a*b) (small : 128*a*b ≤ r^2) :
    -r ≤ 8*x ∧ 8*x ≤ r := by
  have sq : 8*x*(8*x) ≤ r*r := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc 128] at small
    rw [Int.mul_assoc 2] at cs
    rw [show 8*x*(8*x) = 64*(x*x) by rw [show (64:Int)=8*8 by decide]; ac_rfl]
    omega
  have neg : -(8*x)*-(8*x) ≤ r*r := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    exact sq
  have := square_upper _ _ hr neg
  exact ⟨by omega, square_upper _ _ hr sq⟩

variable {n k q : Nat} {A : Matrix n} {u s : Fin n}

/-- Cauchy bounds the cost term and support control bounds the error.
Each contributes at most one eighth of the common scale. -/
theorem raw_cross (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (v : Fin n → Int) (F : Int)
    (small : 128*cost A u s (rowDiff A u s) (rowDiff A u s)*cost A u s v v ≤
      ((k:Int)^2*(per A:Int)^2)^2)
    (hf : 0 ≤ F) (cap : 16*(k:Int)*F ≤ (k:Int)^2*(per A:Int)^2)
    (ctrl : Controlled A u s k (gram A v) F) :
    -((per A:Int)^2) ≤ 4*M A u s (gram A v) (rowDiff A u s) ∧
    4*M A u s (gram A v) (rowDiff A u s) ≤ (per A:Int)^2 := by
  have kp : 0 < (k:Int)^2 := Int.pow_pos (by omega)
  have pp : 0 ≤ (per A:Int)^2 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    exact Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  have cs := cost_cauchy A u s hm hk budget hus (rowDiff A u s) v
  have bound := eighth _ _ _ _ (Int.mul_nonneg (Int.le_of_lt kp) pp) cs small
  have err := error_bound A u s hm.1 (gram A v) F hf ctrl
  rw [Int.mul_assoc 2] at err
  rw [Int.mul_assoc 16] at cap
  rw [M_symm A u s (gram A v) (rowDiff A u s)]
  constructor
  · apply Int.le_of_mul_le_mul_left _ kp
    rw [Int.mul_neg, Int.mul_left_comm _ 4, mixed_identity]
    omega
  · apply Int.le_of_mul_le_mul_left _ kp
    rw [Int.mul_left_comm _ 4, mixed_identity]
    omega

end Minc.Raw
