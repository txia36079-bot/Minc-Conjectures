import Std
namespace Minc

/-- Collect the four residual contributions before dividing by the common
positive factor U. The estimates are entirely integral. -/
theorem assemble_residual (P k U V c T Y Z a L J R m g B l : Int)
    (hu : 0 < U) (eq : R = V*(c*Y-Z*a)-(U*T-c*L))
    (hr : -(10000000000*k*m*m*U*g) ≤ P*(k*k*R) ∧
      P*(k*k*R) ≤ 10000000000*k*m*m*U*g)
    (hy : -(100*P*P*m*U*l) ≤ P*((k*k*V*c-U*P*P)*Y) ∧
      P*((k*k*V*c-U*P*P)*Y) ≤ 100*P*P*m*U*l)
    (hz : -(64*k*m*m*U*(B+g)) ≤ P*(k*k*V*Z*a) ∧
      P*(k*k*V*Z*a) ≤ 64*k*m*m*U*(B+g))
    (hl : -(400040*k*m*m*U*g) ≤ P*(k*k*c*L-U*J) ∧
      P*(k*k*c*L-U*J) ≤ 400040*k*m*m*U*g) :
    -(10000000000*k*m*m*g+100*P*P*m*l+64*k*m*m*(B+g)+400040*k*m*m*g) ≤
      P*(k*k*T-J-P*P*Y) ∧
    P*(k*k*T-J-P*P*Y) ≤
      10000000000*k*m*m*g+100*P*P*m*l+64*k*m*m*(B+g)+400040*k*m*m*g := by
  have split : U*(P*(k*k*T-J-P*P*Y)) =
      P*((k*k*V*c-U*P*P)*Y) - P*(k*k*V*Z*a) + P*(k*k*c*L-U*J) - P*(k*k*R) := by
    rw [eq]
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have sum : U*(10000000000*k*m*m*g+100*P*P*m*l+64*k*m*m*(B+g)+400040*k*m*m*g) =
      10000000000*k*m*m*U*g+100*P*P*m*U*l+64*k*m*m*U*(B+g)+400040*k*m*m*U*g := by
    rw [Int.mul_add,Int.mul_add,Int.mul_add]
    ac_rfl
  constructor <;> apply Int.le_of_mul_le_mul_left _ hu
  · rw [Int.mul_neg,sum,split]
    omega
  · rw [sum,split]
    omega
end Minc
