import GaussianLaws
import Leading

namespace Minc
open Hessian

def cubicGI (a b c d : Int) (X Y : GI) : GI :=
  GI.real a*X*X*X + GI.real (3*b)*X*X*Y + GI.real (3*c)*X*Y*Y + GI.real d*Y*Y*Y

def quadGI (g h : Int) (X Y : GI) : GI :=
  GI.real g*X*X - GI.real h*Y*Y

set_option maxHeartbeats 1600000 in
private theorem cross_identity (a b c d g h N p q : Int) :
    let X : GI := ⟨N*p, 1⟩
    let Y := GI.real (N*q)
    GI.cross (quadGI g h X Y) (cubicGI a b c d X Y) =
      N^4 * (-(a*g*p^4 - 3*(a*h+c*g)*p^2*q^2 - (6*b*h+2*d*g)*p*q^3 - 3*c*h*q^4)) +
      N^2 * ((3*c*g-a*h)*q^2 - 2*a*g*p^2) - a*g := by
  simp only [GI.cross, quadGI, cubicGI, GI.mul_im, GI.mul_re, GI.conj_im, GI.conj_re,
    GI.add_im, GI.add_re, GI.sub_im, GI.sub_re, GI.real_re, GI.real_im, Int.mul_zero,
    Int.zero_mul, Int.add_zero, Int.zero_add, Int.sub_zero, Int.mul_one, Int.one_mul,
    Int.mul_neg]
  simp only [show (6 : Int) = 3+3 from rfl, show (3 : Int) = 2+1 from rfl,
    show (2 : Int) = 1+1 from rfl, Int.pow_succ, Int.pow_zero, Int.mul_one, Int.one_mul,
    Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.neg_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

private theorem leading_exact (d : Nat) (a : Int) :
    Leading d (fun N => (N : Int)^d * a) a := by
  exact ⟨0, by decide, by simp [mag]⟩

private theorem leading_const_zero (d : Nat) (a : Int) :
    Leading (d+1) (fun _ => a) 0 := by
  refine ⟨mag a, mag_nn _, ?_⟩
  intro N hn
  rw [Int.mul_zero, Int.sub_zero, Int.pow_succ]
  apply Int.mul_le_mul_of_nonneg_left _ (mag_nn _)
  have h : 0 < (N : Int)^d := Int.pow_pos (by omega)
  have t := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (N : Int)^d by omega) (Int.ofNat_nonneg N)
  rwa [Int.one_mul] at t

private theorem quartic_leading (A B C : Int) :
    Leading 4 (fun N => (N : Int)^4*A + (N : Int)^2*B - C) A := by
  have e := (leading_exact 2 (1 : Int)).mul (leading_const_zero 1 B)
  have h := ((leading_exact 4 A).add e).sub (leading_const_zero 3 C)
  simpa only [Int.mul_one, Int.one_mul, Int.add_zero, Int.sub_zero] using h

/-- Evaluate at X=Np+i, Y=Nq. The sign of the cross product persists
in the leading coefficient as the common positive scale N grows. -/
theorem wronskian (a b c d g h : Int)
    (sign : ∀ X : GI, 0 < X.im → ∀ Y : Int, 0 < Y →
      GI.cross (quadGI g h X (GI.real Y)) (cubicGI a b c d X (GI.real Y)) ≤ 0)
    (p q : Int) (hq : 0 < q) :
    0 ≤ a*g*p^4 - 3*(a*h+c*g)*p^2*q^2 - (6*b*h+2*d*g)*p*q^3 - 3*c*h*q^4 := by
  apply Int.le_of_not_gt
  intro bad
  have lead := quartic_leading
    (-(a*g*p^4 - 3*(a*h+c*g)*p^2*q^2 - (6*b*h+2*d*g)*p*q^3 - 3*c*h*q^4))
    ((3*c*g-a*h)*q^2 - 2*a*g*p^2) (a*g)
  obtain ⟨K, hK⟩ := lead.positive (by omega)
  let N : Nat := K+1
  have s := sign ⟨N*p,1⟩ (show (0 : Int) < 1 by decide) (N*q) (Int.mul_pos (by omega) hq)
  rw [cross_identity] at s
  exact Int.not_le_of_gt (hK N (by omega)) s

end Minc
