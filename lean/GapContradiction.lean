import Std
namespace Minc

/-- Under a putative small gap, the indicated integer quotient is already
large enough for the test vector. No lower bound on b is needed. -/
private theorem choose_gap_root (b G : Int) (hb : 0 < b)
    (small : (10:Int)^18*G < b*b) :
    ∃ g : Int, 0 ≤ g ∧ G ≤ g*g ∧ 100000000*g ≤ b := by
  let g := b / 100000000
  have h : 0 ≤ g ∧ 100000000*g ≤ b ∧ b < 100000000*(g+1) := by unfold g; omega
  refine ⟨g,h.1,?_,h.2.1⟩
  rw [show (10:Int)^18 = 1000000000000000000 by decide] at small
  by_cases z : g = 0
  · have le := Int.mul_self_le_mul_self (Int.le_of_lt hb) (show b ≤ 100000000 by omega)
    rw [z,Int.zero_mul]
    omega
  have le := Int.mul_self_le_mul_self (Int.le_of_lt hb) (show b ≤ 200000000*g by omega)
  rw [show 200000000*g*(200000000*g) = 40000000000000000*(g*g) by
    rw [show (40000000000000000:Int) = 200000000*200000000 by decide]; ac_rfl] at le
  have := Int.mul_nonneg h.1 h.1
  omega

private theorem gap_entry_term (P k b c cs a ℓ : Int)
    (hp : 0 < P) (hk : 0 < k) (hℓ : 0 < ℓ) (_hc : 0 ≤ c) (hcs : 0 ≤ cs)
    (ha : 0 ≤ a) (cap : k*c ≤ 2*P) (capS : k*cs ≤ 2*P)
    (sparse : ℓ*a ≤ k) (size : 10^6*P^2 ≤ ℓ*b*b) :
    1000000*(k*(2*c*cs*a*P)) ≤ 8*(P*(b*b)) := by
  have prod := Int.mul_le_mul cap capS (Int.mul_nonneg (Int.le_of_lt hk) hcs) (by omega)
  have coeff := Int.mul_le_mul prod sparse (Int.mul_nonneg (Int.le_of_lt hℓ) ha)
    (Int.mul_nonneg (by omega) (by omega))
  have first : ℓ*(k*(2*c*cs*a*P)) ≤ 8*P*(P*P) := by
    apply Int.le_of_mul_le_mul_left _ hk
    calc
      _ = 2*P*(k*c*(k*cs)*(ℓ*a)) := by ac_rfl
      _ ≤ 2*P*(2*P*(2*P)*k) := Int.mul_le_mul_of_nonneg_left coeff (by omega)
      _ = _ := by rw [show (8:Int)=2*2*2 by decide]; ac_rfl
  rw [show (10:Int)^6 = 1000000 by decide, show P^2 = P*P by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]] at size
  apply Int.le_of_mul_le_mul_left _ hℓ
  calc
    _ = 1000000*(ℓ*(k*(2*c*cs*a*P))) := by ac_rfl
    _ ≤ 1000000*(8*P*(P*P)) := Int.mul_le_mul_of_nonneg_left first (by decide)
    _ = 8*P*(1000000*(P*P)) := by ac_rfl
    _ ≤ 8*P*(ℓ*b*b) := Int.mul_le_mul_of_nonneg_left size (by omega)
    _ = _ := by ac_rfl

/-- Sparsity in the chosen column converts an extreme tilt into a
quadratic lower bound for the gap. -/
theorem gap_contradiction (P k b c cs a T ℓ G : Int)
    (hp : 0 < P) (hk : 0 < k) (hb : 0 < b) (hℓ : 0 < ℓ)
    (hc : 0 ≤ c) (hcs : 0 ≤ cs) (ha : 0 ≤ a) (_hG : 0 ≤ G)
    (cap : k*c ≤ 2*P) (capS : k*cs ≤ 2*P)
    (sparse : ℓ*a ≤ k) (size : 10^6*P^2 ≤ ℓ*b*b)
    (tilt : b*b ≤ 100*(-(k*T)))
    (low : ∀ g : Int, 0 ≤ g → G ≤ g*g →
      -(2*c*cs*a*P + 21*(1000*b)*c*g) ≤ P*T) : (10:Int)^18*G ≥ b*b := by
  apply Int.le_of_not_gt
  intro small
  obtain ⟨g,hg,test,lim⟩ := choose_gap_root b G hb small
  have first := gap_entry_term P k b c cs a ℓ hp hk hℓ hc hcs ha cap capS sparse size
  have second : 100000000*(k*(21*(1000*b)*c*g)) ≤ 42000*(P*(b*b)) := by
    have prod := Int.mul_le_mul cap lim (Int.mul_nonneg (by decide) hg) (by omega)
    calc
      _ = 21*(1000*b)*((k*c)*(100000000*g)) := by ac_rfl
      _ ≤ 21*(1000*b)*(2*P*b) := Int.mul_le_mul_of_nonneg_left prod (by omega)
      _ = _ := by rw [show (42000:Int) = 21*1000*2 by decide]; ac_rfl
  have lower := Int.mul_le_mul_of_nonneg_left (low g hg test) (Int.le_of_lt hk)
  rw [Int.mul_neg,Int.mul_add,Int.mul_left_comm k P] at lower
  have upper := Int.mul_le_mul_of_nonneg_left tilt (Int.le_of_lt hp)
  rw [Int.mul_left_comm P 100,Int.mul_neg] at upper
  have pos := Int.mul_pos hp (Int.mul_pos hb hb)
  omega

end Minc
