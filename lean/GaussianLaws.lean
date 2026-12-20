import Gaussian

namespace Minc.GI

theorem add_re (a b : GI) : (a+b).re = a.re + b.re := rfl
theorem add_im (a b : GI) : (a+b).im = a.im + b.im := rfl
theorem sub_re (a b : GI) : (a-b).re = a.re - b.re := rfl
theorem sub_im (a b : GI) : (a-b).im = a.im - b.im := rfl
theorem mul_re (a b : GI) : (a*b).re = a.re*b.re - a.im*b.im := rfl
theorem mul_im (a b : GI) : (a*b).im = a.re*b.im + a.im*b.re := rfl
@[simp] theorem zero_re : (0:GI).re = 0 := rfl
@[simp] theorem zero_im : (0:GI).im = 0 := rfl
@[simp] theorem one_re : (1:GI).re = 1 := rfl
@[simp] theorem one_im : (1:GI).im = 0 := rfl
@[simp] theorem real_re (x : Int) : (real x).re = x := rfl
@[simp] theorem real_im (x : Int) : (real x).im = 0 := rfl
@[simp] theorem conj_re (a : GI) : a.conj.re = a.re := rfl
@[simp] theorem conj_im (a : GI) : a.conj.im = -a.im := rfl

local macro "gi_arith" : tactic =>
  `(tactic| (apply ext <;>
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, real_re, real_im,
      conj_re, conj_im, zero_re, zero_im, one_re, one_im, norm,
      Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul,
      Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega))

theorem add_assoc (a b c : GI) : a+b+c = a+(b+c) := by gi_arith
theorem add_comm (a b : GI) : a+b = b+a := by gi_arith
theorem add_left_comm (a b c : GI) : a+(b+c) = b+(a+c) := by gi_arith
theorem add_right_comm (a b c : GI) : a+b+c = a+c+b := by gi_arith
@[simp] theorem zero_add (a : GI) : 0+a = a := by gi_arith
@[simp] theorem add_zero (a : GI) : a+0 = a := by gi_arith
theorem mul_add (a b c : GI) : a*(b+c) = a*b + a*c := by gi_arith
theorem add_mul (a b c : GI) : (a+b)*c = a*c + b*c := by gi_arith
theorem mul_assoc (a b c : GI) : a*b*c = a*(b*c) := by gi_arith
theorem mul_comm (a b : GI) : a*b = b*a := by gi_arith
theorem mul_left_comm (a b c : GI) : a*(b*c) = b*(a*c) := by gi_arith
theorem mul_right_comm (a b c : GI) : a*b*c = a*c*b := by gi_arith
@[simp] theorem one_mul (a : GI) : 1*a = a := by gi_arith
@[simp] theorem mul_one (a : GI) : a*1 = a := by gi_arith
@[simp] theorem zero_mul (a : GI) : 0*a = 0 := by gi_arith
@[simp] theorem mul_zero (a : GI) : a*0 = 0 := by gi_arith
theorem mul_sub (a b c : GI) : a*(b-c) = a*b - a*c := by gi_arith
theorem sub_mul (a b c : GI) : (a-b)*c = a*c - b*c := by gi_arith
@[simp] theorem sub_self (a : GI) : a-a = 0 := by gi_arith
@[simp] theorem sub_zero (a : GI) : a-0 = a := by gi_arith
@[simp] theorem add_sub_cancel (a b : GI) : a+b-b = a := by gi_arith
@[simp] theorem sub_add_cancel (a b : GI) : a-b+b = a := by gi_arith
theorem real_mul (x y : Int) : real (x*y) = real x * real y := by gi_arith
theorem real_add (x y : Int) : real (x+y) = real x + real y := by gi_arith
@[simp] theorem real_one : real 1 = 1 := rfl
@[simp] theorem real_zero : real 0 = 0 := rfl
theorem mul_conj (a : GI) : a*a.conj = real a.norm := by gi_arith
theorem conj_mul (a b : GI) : (a*b).conj = a.conj * b.conj := by gi_arith

@[simp] theorem norm_zero : (0:GI).norm = 0 := rfl

theorem norm_mul (a b : GI) : (a*b).norm = a.norm * b.norm := by
  have h : real (a*b).norm = real (a.norm * b.norm) := by
    rw [← mul_conj, conj_mul, real_mul, ← mul_conj, ← mul_conj]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  exact congrArg GI.re h

private theorem sq_positive {x : Int} (hx : x ≠ 0) : 0 < x*x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)

private theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : x = 0
  · simp [h]
  · exact Int.le_of_lt (sq_positive h)

theorem norm_nonneg (a : GI) : 0 ≤ a.norm :=
  Int.add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem norm_pos (a : GI) (ha : a ≠ 0) : 0 < a.norm := by
  by_cases h : a.re = 0
  · have g : a.im ≠ 0 := fun e => ha (ext h e)
    simpa [norm,h] using sq_positive g
  · exact Int.add_pos_of_pos_of_nonneg (sq_positive h) (sq_nonneg a.im)

theorem mul_ne_zero {a b : GI} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  have hp := Int.mul_pos (norm_pos a ha) (norm_pos b hb)
  rw [← norm_mul, h, norm_zero] at hp
  omega

end Minc.GI
