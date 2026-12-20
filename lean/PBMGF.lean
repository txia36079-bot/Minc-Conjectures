import PBCompensate
import PBProduct
import PBConditional
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Minc.PB

private theorem mgf_local (p q x : ℝ) (lo : 1/2 ≤ x) (hi : x ≤ 2)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q) (le : q ≤ p) :
    (1-p+p*x)*(1-q+q*x⁻¹) ≤ 1+(p-q+2*(x-1)^2*(p*(1-p))) := by
  have hx : 0 < x := by linarith
  have u : x⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hx];linarith
  have v := mul_le_mul_of_nonneg_right (show x-1 ≤ 1 by linarith) (sub_nonneg.mpr le)
  have w := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul u le hq (by norm_num)) (sub_nonneg.mpr hp.2))
    (sq_nonneg (x-1))
  calc
    _ = 1+(x-1)*(p-q)+(x-1)^2*(x⁻¹*q*(1-p)) := by field_simp; ring
    _ ≤ _ := by linarith

theorem mgf (ps : List ℝ) (k : ℕ) (h : valid ps) (hk : 0 < law ps k)
    (eq : law ps (k+1) = law ps k) (hp : 0 < law ps (k-1))
    (x : ℝ) (lo : 1/2 ≤ x) (hi : x ≤ 2) (M : ℕ)
    (hm : 1+2*(x-1)^2*variance ps ≤ M) :
    (ps.map (fun p => 1-p+p*x)).prod ≤ x^k * 4^(2*M+2) := by
  let p := ps.get
  let q := cond ps k
  let f := fun i => p i-q i+2*(x-1)^2*(p i*(1-p i))
  have hx : 0 < x := by linarith
  have vp (i) : 0 ≤ p i ∧ p i ≤ 1 := h _ (List.get_mem ps i)
  have vq (i) := cond_range h k hk i
  have le (i) : q i ≤ p i := (conditional_curvature h k hp hk eq i).1
  have sumq : ∑ i, q i = (k:ℝ) := by simpa using sum_cond ps k hk
  have sumdiff : ∑ i, (p i-q i) ≤ 1 := by
    have ub := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (show p i ≤ cond ps (k+1) i from (conditional_curvature h k hp hk eq i).2.1))
    rw [sum_cond ps _ (eq.symm ▸ hk)] at ub
    rw [Finset.sum_sub_distrib,sumq]
    push_cast at ub
    linarith
  have vs : variance ps = ∑ i, p i*(1-p i) := by
    unfold variance
    exact (congrArg (fun l : List ℝ => (l.map fun x => x*(1-x)).sum)
      (List.ofFn_get ps).symm).trans (by rw [List.map_ofFn,List.sum_ofFn]; rfl)
  have pos (i) : 0 ≤ f i := add_nonneg (sub_nonneg.mpr (le i))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (vp i).1 (sub_nonneg.mpr (vp i).2)))
  have sumf : ∑ i, f i ≤ (M:ℝ) := by
    unfold f
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← vs]
    linarith
  have bound := product (List.ofFn f) M (by
    intro z hz; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz; exact pos i) (by rwa [List.sum_ofFn])
  have comp := compensate (List.ofFn q) k x⁻¹ (by
    intro z hz; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz; exact vq i)
    (by rwa [List.sum_ofFn]) (inv_pos.mpr hx)
  rw [List.map_ofFn,List.prod_ofFn] at bound comp
  have prod_eq : (ps.map (fun p => 1-p+p*x)).prod = ∏ i, (1-p i+p i*x) := by
    exact (congrArg (fun l : List ℝ => (l.map fun t => 1-t+t*x).prod)
      (List.ofFn_get ps).symm).trans (by rw [List.map_ofFn,List.prod_ofFn]; rfl)
  rw [prod_eq,mul_comm (x^k),← div_le_iff₀ (pow_pos hx k),div_eq_mul_inv,← inv_pow]
  have nn (i) := add_nonneg (sub_nonneg.mpr (vp i).2) (mul_nonneg (vp i).1 hx.le)
  apply le_trans (mul_le_mul_of_nonneg_left comp (Finset.prod_nonneg (fun i _ => nn i)))
  rw [← Finset.prod_mul_distrib]
  apply le_trans _ bound
  exact Finset.prod_le_prod (fun i _ => mul_nonneg (nn i) (add_nonneg
    (sub_nonneg.mpr (vq i).2) (mul_nonneg (vq i).1 (inv_pos.mpr hx).le)))
    (fun i _ => mgf_local _ _ _ lo hi (vp i) (vq i).1 (le i))
end Minc.PB
