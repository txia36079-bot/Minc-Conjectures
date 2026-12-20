import Wronskian
import SquareLimit
namespace Minc.Stable

theorem even_test (a b c d g h : Int)
    (w : ∀ p q : Int, 0 < q →
      0 ≤ a*g*p^4 - 3*(a*h+c*g)*p^2*q^2 - (6*b*h+2*d*g)*p*q^3 - 3*c*h*q^4)
    (p q : Int) (hq : 0 < q) :
    0 ≤ (a*g)*p^4 + (-(3*(a*h+c*g)))*p^2*q^2 + (-(3*c*h))*q^4 := by
  have e := w p q hq
  have f := w (-p) q hq
  have two : (-p)^2 = p^2 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul,Int.mul_neg,Int.neg_neg]
  have four : (-p)^4 = p^4 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul,Int.mul_neg,Int.neg_neg]
  rw [four,two,Int.mul_neg,Int.neg_mul] at f
  simp only [Int.neg_mul]
  omega

theorem at_root (a c g h : Int) (hg : 0 < g) (hh : 0 < h)
    (test : 0 ≤ a*g*h^2 + (-(3*(a*h+c*g)))*h*g + (-(3*c*h))*g^2) :
    a*h ≤ -(3*g*c) := by
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hg hh)
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul, show (3:Int) = 1+1+1 by decide,
    Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,Int.mul_one,Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm] at test ⊢
  omega
end Minc.Stable

namespace Minc.Stable
theorem at_zero (a c g : Int) (ha : 0 < a) (hg : 0 < g)
    (test : 0 ≤ a*g*1^2 + (-(3*(a*0+c*g)))*1*(a+1) + (-(3*c*0))*(a+1)^2) :
    a*0 ≤ -(3*g*c) := by
  simp only [Int.mul_zero,Int.add_zero,Int.zero_add,Int.neg_zero,Int.zero_mul,Int.mul_one,Int.pow_succ,
    Int.pow_zero,Int.neg_mul,Int.one_mul] at test ⊢
  have k : 3*c*(a+1) ≤ a := by
    apply Int.le_of_mul_le_mul_left _ hg
    rw [← Int.mul_assoc 3 c g,Int.mul_right_comm _ g (a+1),
      Int.mul_comm (3*c*(a+1)) g,Int.mul_comm a g] at test
    omega
  by_cases pos : 0 < c
  · have le := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 3*c by omega) (show 0 ≤ a+1 by omega)
    rw [Int.one_mul] at le
    omega
  · have le := Int.mul_le_mul_of_nonneg_left (show c ≤ 0 by omega) (show 0 ≤ 3*g by omega)
    rw [Int.mul_zero] at le
    omega
end Minc.Stable

namespace Minc.Stable
theorem mixed_bound (a b c d g h : Int) (ha : 0 < a) (hg : 0 < g) (hh : 0 ≤ h)
    (sign : ∀ X : GI, 0 < X.im → ∀ Y : Int, 0 < Y →
      GI.cross (quadGI g h X (GI.real Y)) (cubicGI a b c d X (GI.real Y)) ≤ 0) :
    0 ≤ a*h ∧ a*h ≤ -(3*g*c) := by
  have e := even_test _ _ _ _ _ _ (wronskian a b c d g h sign)
  have f := rational_square_test _ _ _ e
  refine ⟨Int.mul_nonneg (Int.le_of_lt ha) hh, ?_⟩
  by_cases h0 : h = 0
  · subst h
    exact at_zero a c g ha hg (f 1 (a+1) (by decide) (by omega))
  exact at_root a c g h hg (by omega) (f h g hh hg)
end Minc.Stable
