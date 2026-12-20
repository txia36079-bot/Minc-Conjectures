import Average

namespace Minc
open Average
variable {ι : Type}

/-- A nonzero integer has square at least its absolute value. -/
private theorem discrete_one (x : Int) :
    2*max x 0 ≤ x*x+x := by
  by_cases h : 0 ≤ x
  · rw [Int.max_eq_left h]
    by_cases z : x = 0
    · simp [z]
    have := Int.mul_nonneg h (show 0 ≤ x-1 by omega)
    rw [Int.mul_sub,Int.mul_one] at this
    omega
  · rw [Int.max_eq_right (by omega : x ≤ 0)]
    have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -(x+1) by omega)
    rw [Int.neg_mul_neg,Int.mul_add,Int.mul_one] at this
    omega

private theorem energy_general (xs : List ι) (z : ι → Int) :
    2*total xs (fun j => max (z j) 0) ≤
    total xs (fun j => z j*z j) + total xs z := by
  induction xs with
  | nil => simp [total]
  | cons j xs ih =>
    have h := discrete_one (z j)
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem integer_energy (xs : List ι) (z : ι → Int) (hz : total xs z = 0) :
    2*total xs (fun j => max (z j) 0) ≤ total xs (fun j => z j*z j) := by
  simpa only [hz,Int.add_zero] using energy_general xs z

private theorem energy_strict (xs : List ι) (z : ι → Int) (i : ι)
    (hi : i ∈ xs) (large : 2 ≤ z i) :
    2*total xs (fun j => max (z j) 0) + 2 ≤
    total xs (fun j => z j*z j) + total xs z := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    rcases List.mem_cons.mp hi with eq | mem
    · subst j
      have h := Int.mul_le_mul (show (2:Int) ≤ z i from large)
        (show 1 ≤ z i - 1 by omega) (by decide) (by omega)
      rw [Int.mul_sub,Int.mul_one] at h
      have rest := energy_general xs z
      simp only [total, List.map_cons, List.sum_cons,
        Int.max_eq_left (show 0 ≤ z i by omega)] at rest ⊢
      omega
    · have h := discrete_one (z j)
      have rest := ih mem
      simp only [total, List.map_cons, List.sum_cons] at rest ⊢
      omega

theorem integer_energy_large (xs : List ι) (z : ι → Int) (hz : total xs z = 0)
    (i : ι) (hi : i ∈ xs) (large : 2 ≤ z i) :
    2*total xs (fun j => max (z j) 0) + 2 ≤ total xs (fun j => z j*z j) := by
  simpa only [hz,Int.add_zero] using energy_strict xs z i hi large

end Minc
