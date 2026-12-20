import Average

namespace Minc
open Average
variable {ι : Type}

/-- Choose a separating level. A positive entry adds a lower constraint
and a negative one adds an upper constraint. The pair hypothesis ensures
that the new level preserves every earlier constraint. -/
private theorem pair_level (xs : List ι) (z f : ι → Int) (B : Int)
    (h : ∀ j ∈ xs, ∀ a ∈ xs, 0 < z j → z a < 0 → f j - f a ≤ B) :
    ∃ c : Int, ∀ i ∈ xs, (0 < z i → f i ≤ B+c) ∧ (z i < 0 → c ≤ f i) := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨c,hc⟩ := ih (fun j hj a ha =>
      h j (List.mem_cons_of_mem x hj) a (List.mem_cons_of_mem x ha))
    by_cases p : 0 < z x
    · refine ⟨max c (f x - B), ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with e | m
      · subst i; omega
      have := h x (by simp) i (List.mem_cons_of_mem x m) p
      have := hc i m
      omega
    by_cases n : z x < 0
    · refine ⟨min c (f x), ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with e | m
      · subst i; omega
      have hh := h i (List.mem_cons_of_mem x m) x (by simp)
      have := hc i m
      omega
    refine ⟨c, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with e | m
    · subst i; omega
    exact hc i m

private theorem sum_level (xs : List ι) (z f : ι → Int) (B c : Int)
    (h : ∀ i ∈ xs, (0 < z i → f i ≤ B+c) ∧ (z i < 0 → c ≤ f i)) :
    total xs (fun i => z i*f i) ≤ B*total xs (fun i => max (z i) 0) + c*total xs z := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have tail := ih (fun i hi => h i (List.mem_cons_of_mem x hi))
    have head : z x*f x ≤ B*max (z x) 0 + c*z x := by
      by_cases p : 0 < z x
      · have lt := Int.mul_le_mul_of_nonneg_right ((h x (by simp)).1 p) (Int.le_of_lt p)
        rw [Int.mul_comm, show max (z x) 0 = z x by omega, ← Int.add_mul]
        exact lt
      rw [show max (z x) 0 = 0 by omega, Int.mul_zero, Int.zero_add]
      by_cases n : z x < 0
      · have lt := Int.mul_le_mul_of_nonneg_right ((h x (by simp)).2 n)
          (show 0 ≤ -z x by omega)
        rw [Int.mul_neg, Int.mul_neg] at lt
        rw [Int.mul_comm]
        omega
      rw [show z x = 0 by omega, Int.zero_mul, Int.mul_zero]
      exact Int.le_refl _
    simp only [total,List.map_cons,List.sum_cons,Int.mul_add] at tail ⊢
    omega

theorem pair_sum (xs : List ι) (z f : ι → Int) (B : Int) (hz : total xs z = 0)
    (h : ∀ j ∈ xs, ∀ a ∈ xs, 0 < z j → z a < 0 → f j - f a ≤ B) :
    total xs (fun i => z i*f i) ≤ B*total xs (fun i => max (z i) 0) := by
  obtain ⟨c,hc⟩ := pair_level xs z f B h
  simpa only [hz,Int.mul_zero,Int.add_zero] using sum_level xs z f B c hc

end Minc
