import Std

namespace Minc

private theorem lead_product (x y a b : Int) (hx : -a ≤ x ∧ x ≤ a)
    (hy : -b ≤ y ∧ y ≤ b) : -(a*b) ≤ x*y ∧ x*y ≤ a*b := by
  have t := Int.mul_nonneg (show 0 ≤ a-x by omega) (show 0 ≤ b-y by omega)
  have u := Int.mul_nonneg (show 0 ≤ a+x by omega) (show 0 ≤ b+y by omega)
  have v := Int.mul_nonneg (show 0 ≤ a-x by omega) (show 0 ≤ b+y by omega)
  have w := Int.mul_nonneg (show 0 ≤ a+x by omega) (show 0 ≤ b-y by omega)
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] at t u v w
  omega

theorem leading_residual (P k c U V m y l : Int)
    (hp : 0 < P) (hk : 0 < k) (hc : 0 < c) (hu : 0 < U) (hm : 0 ≤ m) (_hl : 0 ≤ l)
    (width : 1000*m ≤ P) (close : -m ≤ k*c-P ∧ k*c-P ≤ m)
    (err : -(20*m*U*c) ≤ P*(V-U*c) ∧ P*(V-U*c) ≤ 20*m*U*c)
    (hy : -l ≤ y ∧ y ≤ l) :
    -(100*P*P*m*U*l) ≤ P*((k*k*V*c-U*P*P)*y) ∧
    P*((k*k*V*c-U*P*P)*y) ≤ 100*P*P*m*U*l := by
  have pd := Int.le_of_lt (Int.mul_pos hk hc)
  have pk := Int.le_of_lt (Int.mul_pos (Int.mul_pos hk hk) hc)
  have pu := Int.le_of_lt (Int.mul_pos hp hu)
  have mu := Int.mul_nonneg hm (Int.le_of_lt hu)
  have nn := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hp hp)) mu
  have q := lead_product (k*c-P) (k*c+P) m (3*P) close (by omega)
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm P (k*c)] at q
  have a := Int.mul_le_mul_of_nonneg_left q.1 pu
  have b := Int.mul_le_mul_of_nonneg_left q.2 pu
  have r : P*U*(m*(3*P)) = 3*(P*P*(m*U)) := by ac_rfl
  rw [Int.mul_neg,r] at a
  rw [r] at b
  have l₁ := Int.mul_le_mul_of_nonneg_left err.1 pk
  have l₂ := Int.mul_le_mul_of_nonneg_left err.2 pk
  have fact : k*k*c*(20*m*U*c) = 20*(k*c*(k*c)*(m*U)) := by ac_rfl
  rw [Int.mul_neg,fact] at l₁
  rw [fact] at l₂
  have cap : k*c ≤ 2*P := by omega
  have bound := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul cap cap pd (by omega)) mu
  rw [show 2*P*(2*P)*(m*U) = 4*(P*P*(m*U)) by
    rw [show (4:Int) = 2*2 by rfl]; ac_rfl] at bound
  have eq : P*(k*k*V*c-U*P*P) = k*k*c*(P*(V-U*c)) +
      P*U*(k*c*(k*c)+k*c*P-(k*c*P+P*P)) := by
    simp only [Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  rw [← Int.mul_assoc P _ y]
  apply lead_product _ _ _ _ _ hy
  rw [eq,show 100*P*P*m*U = 100*(P*P*(m*U)) by ac_rfl]
  omega

end Minc
