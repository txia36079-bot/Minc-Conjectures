import PBBase

namespace Minc.PB

theorem concave {ps : List ℝ} (h : valid ps) (i j : ℤ) (ij : i ≤ j) :
    law ps (i-1)*law ps (j+1) ≤ law ps i*law ps j := by
  induction ps generalizing i j with
  | nil =>
    have : i-1 ≠ 0 ∨ j+1 ≠ 0 := by omega
    simp only [law]
    split_ifs <;> norm_num <;> omega
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have hq := sub_nonneg.mpr hp.2
    have a := ih (tail h) i j ij
    have b := ih (tail h) (i-1) (j-1) (by omega)
    have c := ih (tail h) (i-1) j (by omega)
    have d : law ps (i-1)*law ps j ≤ law ps i*law ps (j-1) := by
      rcases eq_or_lt_of_le ij with rfl|lt
      · exact le_of_eq (mul_comm _ _)
      simpa only [sub_add_cancel] using ih (tail h) i (j-1) (by omega)
    rw [sub_add_cancel] at b
    simp only [law,add_sub_cancel_right]
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (1-p)),
      mul_le_mul_of_nonneg_left b (sq_nonneg p),
      mul_le_mul_of_nonneg_left c (mul_nonneg hp.1 hq),
      mul_le_mul_of_nonneg_left d (mul_nonneg hp.1 hq)]

theorem mode {ps : List ℝ} (h : valid ps) (k : ℤ) (eq : law ps (k+1) = law ps k)
    (pos : 0 < law ps k) (j : ℤ) : law ps j ≤ law ps k := by
  by_cases hj : j < k
  · have l : ∀ m : ℕ, law ps (k-m) ≤ law ps k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have t := concave h (k-m) k (by omega)
        rw [eq] at t
        rw [show k-↑(m+1:ℕ)=k-m-1 by omega]
        exact le_trans (le_of_mul_le_mul_right t pos) ih
    simpa only [show k-↑(k-j).toNat = j by omega] using l (k-j).toNat
  have r : ∀ m : ℕ, law ps (k+1+m) ≤ law ps k := by
    intro m
    induction m with
    | zero => simp [eq]
    | succ m ih =>
      have t := concave h (k+1) (k+1+m) (by omega)
      rw [add_sub_cancel_right,eq] at t
      rw [show k+1+↑(m+1:ℕ)=k+1+m+1 by omega]
      exact le_trans (le_of_mul_le_mul_left t pos) ih
  by_cases h' : j=k
  · rw [h']
  simpa only [show k+1+↑(j-k-1).toNat = j by omega] using r (j-k-1).toNat

end Minc.PB
