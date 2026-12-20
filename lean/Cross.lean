import GaussianLaws

namespace Minc.GI

private theorem cross_coords (x y : GI) :
    cross x y = x.re * (-y.im) + x.im * y.re := rfl

theorem cross_add (x y z : GI) :
    cross (x + y) z = cross x z + cross y z := by
  change (x.re + y.re) * (-z.im) + (x.im + y.im) * z.re = _
  rw [cross_coords, cross_coords, Int.add_mul, Int.add_mul]
  omega

theorem cross_real_mul (c : Int) (x y : GI) :
    cross (real c * x) y = c * cross x y := by
  change (c * x.re - 0 * x.im) * (-y.im) + (c * x.im + 0 * x.re) * y.re = _
  simp only [cross_coords, Int.zero_mul, Int.sub_zero, Int.add_zero, Int.mul_add, Int.mul_assoc]

theorem cross_swap (x y : GI) : cross x y = -cross y x := by
  rw [cross_coords, cross_coords, Int.mul_neg, Int.mul_neg, Int.mul_comm y.re,
    Int.mul_comm y.im]
  omega

theorem cross_zero_left (y : GI) : cross 0 y = 0 := by
  change (0 : Int) * (-y.im) + 0 * y.re = 0
  simp

theorem cross_sum_neg {ι : Type} (l : List ι) (f : ι → GI) (y : GI)
    (hl : l ≠ []) (hf : ∀ i ∈ l, cross (f i) y < 0) : cross (sum l f) y < 0 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    change cross (f a + sum l f) y < 0
    rw [cross_add]
    have neg := hf a (by simp)
    by_cases h : l = []
    · subst l
      change cross (f a) y + cross 0 y < 0
      rw [cross_zero_left, Int.add_zero]
      exact neg
    have rest := ih h (fun i hi => hf i (List.mem_cons_of_mem a hi))
    omega

theorem cross_sum_nonpos {ι : Type} (l : List ι) (f : ι → GI) (y : GI)
    (hf : ∀ i ∈ l, cross (f i) y ≤ 0) : cross (sum l f) y ≤ 0 := by
  induction l with
  | nil => change cross 0 y ≤ 0; rw [cross_zero_left]; exact Int.le_refl _
  | cons a l ih =>
    change cross (f a + sum l f) y ≤ 0
    rw [cross_add]
    have head := hf a (by simp)
    have rest := ih (fun i hi => hf i (List.mem_cons_of_mem a hi))
    omega

theorem cross_sum_eq_zero {ι : Type} (l : List ι) (f : ι → GI) (y : GI)
    (hf : ∀ i ∈ l, cross (f i) y ≤ 0) (hz : cross (sum l f) y = 0) :
    ∀ i ∈ l, cross (f i) y = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change cross (f a + sum l f) y = 0 at hz
    rw [cross_add] at hz
    have head := hf a (by simp)
    have tail := fun i hi => hf i (List.mem_cons_of_mem a hi)
    have rest := cross_sum_nonpos l f y tail
    intro i hi
    rcases List.mem_cons.mp hi with e | m
    · subst i
      omega
    exact ih tail (by omega) i m

end Minc.GI
