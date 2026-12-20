import PBBase
namespace Minc.PB

/-- Charge each variance to increments of the conditional success probability. -/
theorem local_curvature (p a b c L : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1) (hl : 0 ≤ L ∧ L ≤ 1)
    (prev : (1-p)*b = p*L*(1-a)) (next : (1-p)*c = p*(1-b)) :
    b ≤ p ∧ p ≤ c ∧ (1-L)*(p*(1-p)) ≤ c-a := by
  have bp : b ≤ p := by nlinarith [mul_le_mul_of_nonneg_left hbc (sub_nonneg.mpr hp.2)]
  have pc : p ≤ c := by nlinarith [mul_le_mul_of_nonneg_left hbc hp.1]
  refine ⟨bp,pc,?_⟩
  by_cases z : p = 0
  · rw [z,zero_mul,mul_zero]; exact sub_nonneg.mpr (hab.trans hbc)
  have eq : L*(1-a)*c = b*(1-b) := by
    apply mul_left_cancel₀ z
    calc
      p*(L*(1-a)*c) = (p*L*(1-a))*c := by ring
      _ = b*((1-p)*c) := by rw [← prev]; ring
      _ = p*(b*(1-b)) := by rw [next]; ring
  have h := mul_le_mul pc (sub_le_sub_left (hab.trans bp) 1)
    (sub_nonneg.mpr hp.2) (hp.1.trans pc)
  calc
    (1-L)*(p*(1-p)) ≤ (1-L)*(c*(1-a)) := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hl.2)
    _ = (c-b)*(1-a)+b*(b-a) := by linarith
    _ ≤ c-a := by
      have h₁ := mul_nonneg (sub_nonneg.mpr hbc) ha
      have h₂ := mul_nonneg (sub_nonneg.mpr (bp.trans hp.2)) (sub_nonneg.mpr hab)
      nlinarith
end Minc.PB
