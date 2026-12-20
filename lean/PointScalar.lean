import Std
namespace Minc

theorem point_mul (x y a b : Int) (hx : -a ≤ x ∧ x ≤ a)
    (hy : -b ≤ y ∧ y ≤ b) : -(a*b) ≤ x*y ∧ x*y ≤ a*b := by
  have h₁ := Int.mul_nonneg (show 0 ≤ a-x by omega) (show 0 ≤ b-y by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ a+x by omega) (show 0 ≤ b+y by omega)
  have h₃ := Int.mul_nonneg (show 0 ≤ a-x by omega) (show 0 ≤ b+y by omega)
  have h₄ := Int.mul_nonneg (show 0 ≤ a+x by omega) (show 0 ≤ b-y by omega)
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] at h₁ h₂ h₃ h₄
  omega

theorem point_scalar (P m U c V T Y L R g y : Int)
    (hp : 0 < P) (hu : 0 < U) (hc : 0 < c)
    (hm : 0 ≤ m) (_hg : 0 ≤ g) (hy : 0 ≤ y)
    (eq : R = V*Y-(U*T-c*L))
    (hv : -(20*m*(U*c)) ≤ P*(V-U*c) ∧ P*(V-U*c) ≤ 20*m*(U*c))
    (hY : -y ≤ Y ∧ Y ≤ y)
    (hl : -(20*m*U*g) ≤ P*L ∧ P*L ≤ 20*m*U*g)
    (hr : -(P*U*c*m*g) ≤ P*P*R ∧ P*P*R ≤ P*U*c*m*g) :
    -(21*m*c*(y+g)) ≤ P*(T-c*Y) ∧ P*(T-c*Y) ≤ 21*m*c*(y+g) := by
  have hvy := point_mul _ _ _ _ hv hY
  have hcl := point_mul _ _ _ _ (show -c ≤ c ∧ c ≤ c by omega) hl
  have hpr : -(U*c*m*g) ≤ P*R ∧ P*R ≤ U*c*m*g := by
    constructor <;> apply Int.le_of_mul_le_mul_left _ hp
    · rw [Int.mul_neg, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
      exact hr.1
    · rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
      exact hr.2
  have split : U*(P*(T-c*Y)) = P*(V-U*c)*Y + c*(P*L) - P*R := by
    rw [eq]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have slack := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hu)
    (Int.mul_nonneg (Int.le_of_lt hc) hm)) hy
  rw [show 20*m*(U*c)*y = 20*(U*(c*m)*y) by ac_rfl] at hvy
  rw [show c*(20*m*U*g) = 20*(U*c*m*g) by ac_rfl] at hcl
  have bound : U*(21*m*c*(y+g)) = 21*(U*(c*m)*y) + 21*(U*c*m*g) := by
    rw [Int.mul_add, Int.mul_add]
    ac_rfl
  constructor <;> apply Int.le_of_mul_le_mul_left _ hu
  · rw [Int.mul_neg, bound, split]
    omega
  · rw [bound, split]
    omega

end Minc
