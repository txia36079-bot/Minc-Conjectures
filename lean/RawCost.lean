import RawIdentity
import RawPSD

namespace Minc.Raw
variable {n k q : Nat} (A : Matrix n) (u s : Fin n)

private theorem cost_square (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))

private theorem scale_nonneg : 0 ≤ (per A : Int)^2 := by
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  exact cost_square _

theorem cost_nonneg (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (hus : u ≠ s) (x : Fin n → Int) : 0 ≤ cost A u s x x :=
  Int.add_nonneg (M_psd A u s hm hk budget hus _)
    (Int.mul_nonneg (scale_nonneg A) (dot_nonneg _))

private theorem combine (a b X Y U V : Int)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ha : a*a ≤ X*Y) (hb : b*b ≤ U*V) :
    (a+b)*(a+b) ≤ 2*(X+U)*(Y+V) := by
  have s := cost_square (a-b)
  have p := Int.mul_nonneg hx hv
  have q := Int.mul_nonneg hu hy
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at s
  rw [Int.mul_assoc 2]
  simp only [Int.add_mul,Int.mul_add]
  omega

theorem cost_cauchy (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (hus : u ≠ s) (x y : Fin n → Int) :
    cost A u s x y * cost A u s x y ≤ 2 * cost A u s x x * cost A u s y y := by
  unfold cost
  have p := scale_nonneg A
  apply combine _ _ _ _ _ _ (M_psd A u s hm hk budget hus _)
    (M_psd A u s hm hk budget hus _) (Int.mul_nonneg p (dot_nonneg _))
    (Int.mul_nonneg p (dot_nonneg _)) (M_cauchy A u s hm hk budget hus _ _)
  have h := Int.mul_le_mul_of_nonneg_left (dot_cauchy (image A x) (image A y)) (Int.mul_nonneg p p)
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h

end Minc.Raw
