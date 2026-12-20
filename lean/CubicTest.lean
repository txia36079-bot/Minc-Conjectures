import Wronskian

namespace Minc

def derivGI (a b c : Int) (X : GI) : GI :=
  GI.real a * X*X + GI.real (2*b)*X + GI.real c

private theorem test_upper (a r s t v d : Int) (ha : 0 < a)
    (hr : -(15*a) ≤ r ∧ r ≤ 15*a)
    (hs : -(47*a) ≤ s ∧ s ≤ 47*a)
    (ht : 2*a ≤ t) (hv : -(59*a) ≤ v)
    (ineq : t*(v+d) ≤ r*s) : d ≤ 1000*a := by
  have up : r*s ≤ (15*a)*(47*a) := by
    have p := Int.mul_nonneg (show 0 ≤ 15*a-r by omega) (show 0 ≤ 47*a+s by omega)
    have q := Int.mul_nonneg (show 0 ≤ 15*a+r by omega) (show 0 ≤ 47*a-s by omega)
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] at p q
    omega
  apply Int.le_of_not_gt
  intro bad
  have l := Int.mul_le_mul ht (show 941*a ≤ v+d by omega) (show 0 ≤ 941*a by omega)
    (show 0 ≤ t by omega)
  have pos := Int.mul_pos ha ha
  rw [Int.mul_assoc 15, Int.mul_left_comm a 47] at up
  rw [Int.mul_assoc 2, Int.mul_left_comm a 941] at l
  omega

private theorem test_coords (a b c d : Int) (X : GI) :
    GI.cross (derivGI a b c X) (cubicGI a b c d X 1) ≤ 0 →
    (derivGI a b c X).im * (cubicGI a b c d X 1).re ≤
    (derivGI a b c X).re * (cubicGI a b c d X 1).im := by
  simp only [GI.cross, GI.mul_im, GI.conj_im, GI.conj_re, Int.mul_neg]
  omega

private theorem transfer_ineq {x y z w X Y Z W : Int} (h : x*y ≤ z*w)
    (ex : x = X) (ey : y = Y) (ez : z = Z) (ew : w = W) : X*Y ≤ Z*W := by
  rw [← ex, ← ey, ← ez, ← ew]
  exact h

/-- Tests at 2+i and −2+i suffice to control the constant coefficient.
The imaginary part of the derivative has opposite signs at the two tests. -/
theorem cubic_test (a b c d : Int) (ha : 0 < a) (hb : -a ≤ b ∧ b ≤ a)
    (hc : -(8*a) ≤ c ∧ c ≤ 8*a)
    (sg : ∀ X : GI, 0 < X.im → GI.cross (derivGI a b c X) (cubicGI a b c d X 1) ≤ 0) :
    -(1000*a) ≤ d ∧ d ≤ 1000*a := by
  have hp := test_coords a b c d ⟨2,1⟩ (sg _ (by decide))
  have hn := test_coords a b c d ⟨-2,1⟩ (sg _ (by decide))
  simp only [derivGI, cubicGI, GI.add_re, GI.add_im, GI.mul_re, GI.mul_im, GI.real_re,
    GI.real_im, GI.one_re, GI.one_im, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.sub_zero, Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_comm _ 2] at hp hn
  constructor
  · have h := test_upper a (3*a-4*b+c) (11*a-12*b+3*c) (4*a-2*b)
      (2*a-9*b+6*c) (-d) ha (by omega) (by omega) (by omega) (by omega) (by
        rw [show 4*a-2*b = -(-4*a+2*b) by omega,
            show 2*a-9*b+6*c + -d = -(-2*a+9*b-6*c+d) by omega, Int.neg_mul_neg]
        apply transfer_ineq hn <;> omega)
    omega
  · apply test_upper a (3*a+4*b+c) (11*a+12*b+3*c) (4*a+2*b)
      (2*a+9*b+6*c) d ha (by omega) (by omega) (by omega) (by omega)
    apply transfer_ineq hp <;> omega

end Minc
