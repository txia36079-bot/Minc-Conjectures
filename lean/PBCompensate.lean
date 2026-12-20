import PBBase
namespace Minc.PB

theorem compensate (qs : List ℝ) (k : ℕ) (x : ℝ) (h : valid qs)
    (mass : qs.sum = (k:ℝ)) (hx : 0 < x) :
    x^k ≤ (qs.map (fun q => 1-q+q*x)).prod := by
  cases qs with
  | nil =>
    simp only [List.sum_nil] at mass
    have hk : k = 0 := by exact_mod_cast mass.symm
    simp [hk]
  | cons p qs =>
    induction qs generalizing p k with
    | nil =>
      have hp := h p (by simp)
      simp only [List.sum_cons,List.sum_nil,add_zero] at mass
      have hk : k ≤ 1 := by exact_mod_cast (mass ▸ hp.2 : (k:ℝ) ≤ 1)
      have eq : k = 0 ∨ k = 1 := by omega
      rcases eq with rfl|rfl <;> simp [mass]
    | cons q qs ih =>
      have hp := h p (by simp)
      have hq := h q (by simp)
      have hv := tail (tail h)
      have sn : 0 ≤ qs.sum := by
        clear ih h mass
        induction qs with
        | nil => simp
        | cons r rs rec =>
          rw [List.sum_cons]
          exact add_nonneg (hv r (by simp)).1 (rec (tail hv))
      have pn : 0 ≤ (qs.map (fun t => 1-t+t*x)).prod := by
        clear ih h mass sn
        induction qs with
        | nil => simp
        | cons r rs rec =>
          have hr := hv r (by simp)
          rw [List.map_cons,List.prod_cons]
          exact mul_nonneg (add_nonneg (sub_nonneg.mpr hr.2) (mul_nonneg hr.1 hx.le)) (rec (tail hv))
      simp only [List.sum_cons] at mass
      simp only [List.map_cons,List.prod_cons,← mul_assoc]
      by_cases lo : p+q ≤ 1
      · have val : valid ((p+q)::qs) := by
          intro t ht
          rcases List.mem_cons.mp ht with rfl|hm
          · exact ⟨add_nonneg hp.1 hq.1,lo⟩
          exact hv t hm
        have eq : 1-(p+q)+(p+q)*x ≤ (1-p+p*x)*(1-q+q*x) := by
          nlinarith only [mul_nonneg (mul_nonneg hp.1 hq.1) (sq_nonneg (x-1))]
        have a := ih k _ val (by rw [List.sum_cons]; linarith)
        exact le_trans a (mul_le_mul_of_nonneg_right eq pn)
      · have val : valid ((p+q-1)::qs) := by
          intro t ht
          rcases List.mem_cons.mp ht with rfl|hm
          · constructor <;> linarith
          exact hv t hm
        have eq : x*(1-(p+q-1)+(p+q-1)*x) ≤ (1-p+p*x)*(1-q+q*x) := by
          nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2))
            (sq_nonneg (x-1))]
        cases k with
        | zero => simp at mass; linarith
        | succ k =>
          have a := ih k _ val (by rw [List.sum_cons]; rw [Nat.cast_succ] at mass; linarith)
          rw [pow_succ']
          apply le_trans (mul_le_mul_of_nonneg_left a hx.le)
          rw [List.map_cons,List.prod_cons,← mul_assoc]
          exact mul_le_mul_of_nonneg_right eq pn
end Minc.PB
