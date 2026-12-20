import PBBase
import Mathlib.Data.Real.Archimedean

namespace Minc.PB

private theorem block_growth (i : ℕ) : 4 + (i:ℝ) ≤ (4:ℝ)^(i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem product_aux (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x) :
    ∃ n : ℕ, (n:ℝ) ≤ 2*xs.sum ∧ 2*xs.sum < n+1 ∧
      (xs.map (fun x => 1+x)).prod ≤ (4:ℝ)^n*(1+(2*xs.sum-n)) := by
  induction xs with
  | nil => exact ⟨0,by simp,by simp,by simp⟩
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    obtain ⟨n,lo,hi,cap⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [List.sum_cons,List.map_cons,List.prod_cons]
    have prod := mul_le_mul_of_nonneg_left cap (show 0 ≤ 1+x by linarith)
    have pn : 0 ≤ (4:ℝ)^n := pow_nonneg (by norm_num) _
    by_cases small : 2*(x+xs.sum) < n+1
    · refine ⟨n,by linarith,small,prod.trans ?_⟩
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith) pn
    · have ex : ∃ i : ℕ, 2*(x+xs.sum) < ((n+i+1:ℕ):ℝ)+1 := by
        obtain ⟨i,hi'⟩ := exists_nat_gt (2*(x+xs.sum))
        refine ⟨i,?_⟩
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      let i := Nat.find ex
      have upper : 2*(x+xs.sum) < ((n+i+1:ℕ):ℝ)+1 := Nat.find_spec ex
      have lower : ((n+i+1:ℕ):ℝ) ≤ 2*(x+xs.sum) := by
        by_cases eq : i = 0
        · rw [eq,Nat.add_zero,Nat.cast_succ]
          exact le_of_not_gt small
        · have e := Nat.find_min ex (show i-1 < i by omega)
          rw [show n+(i-1)+1 = n+i by omega,← Nat.cast_succ] at e
          exact le_of_not_gt e
      refine ⟨n+i+1,lower,upper,prod.trans ?_⟩
      rw [mul_left_comm, Nat.add_assoc, pow_add, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ pn
      have g := block_growth i
      push_cast at upper lower ⊢
      have u := mul_le_mul_of_nonneg_left (show 1+(2*xs.sum-n) ≤ 2 by linarith)
        (show 0 ≤ 1+x by linarith)
      have v := mul_le_mul_of_nonneg_left (show 1 ≤ 1+(2*(x+xs.sum)-(n+(i:ℝ)+1)) by linarith)
        (show 0 ≤ (4:ℝ)^(i+1) by linarith [Nat.cast_nonneg (α := ℝ) i])
      linarith

theorem product (xs : List ℝ) (M : ℕ) (h : ∀ x ∈ xs, 0 ≤ x) (bound : xs.sum ≤ M) :
    (xs.map (fun x => 1+x)).prod ≤ (4:ℝ)^(2*M+2) := by
  obtain ⟨n,lo,hi,cap⟩ := product_aux xs h
  have lim : n ≤ 2*M := by exact_mod_cast (show (n:ℝ) ≤ 2*M by linarith)
  apply cap.trans
  calc
    _ ≤ (4:ℝ)^n*4 := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by norm_num) _)
    _ = _ := (pow_succ (4:ℝ) n).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
end Minc.PB
