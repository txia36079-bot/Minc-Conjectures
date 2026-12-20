import TripleLaguerre
import CubicEstimate

namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

theorem cubic_diagonal (hc : cs.Nodup) (len : cs.length = rs.length + 3)
    (r : Fin n) (hr : r ∉ rs) (y z : Fin n → Int) (hy : ∀ j, 0 ≤ y j)
    (e : Int) (ha : 0 < tri A rs cs y y y) (he : 0 < e)
    (hb : -tri A rs cs y y y*e ≤ tri A rs cs y y z ∧ tri A rs cs y y z ≤ tri A rs cs y y y*e)
    (h₂ : -tri A rs cs y y y*e^2 ≤ tri A rs cs y z z ∧ tri A rs cs y z z ≤ tri A rs cs y y y*e^2) :
    -1000*tri A rs cs y y y*e^3 ≤ tri A rs cs z z z ∧
      tri A rs cs z z z ≤ 1000*tri A rs cs y y y*e^3 := by
  apply cubic_estimate _ _ _ _ e ha he hb h₂
  intro m l
  let x := fun i => m*y i+l*z i
  let T := tri A rs cs
  have lin (w v) : T x w v = m*T y w v + l*T z w v := by
    unfold x T
    rw [tri_add,tri_scale,tri_scale]
  have mid (w v) : T w x v = m*T w y v + l*T w z v := by
    unfold T at lin ⊢
    rw [tri_flip A rs cs w x v hc,lin,tri_flip A rs cs y w v hc,tri_flip A rs cs z w v hc]
  have last (w v) : T w v x = m*T w v y + l*T w v z := by
    unfold T at lin ⊢
    rw [tri_rot A rs cs w v x hc,lin,← tri_rot A rs cs w v y hc,← tri_rot A rs cs w v z hc]
  have e1 : T z y y = T y y z := (tri_rot A rs cs y y z hc).symm
  have e2 : T y z y = T y y z := tri_swap A rs cs y z y
  have e3 : T z y z = T y z z := tri_flip A rs cs z y z hc
  have e4 : T z z y = T y z z := tri_rot A rs cs z z y hc
  have h : T y y x*T x x x ≤ T y x x*T y x x :=
    (tri_laguerre A rs cs hc len r hr y x hy ha).2
  have f : T y y x = T y y y*m + T y y z*l := by rw [last,Int.mul_comm m,Int.mul_comm l]
  have g : T y x x = T y y y*m*m+2*T y y z*m*l+T y z z*l*l := by
    simp only [mid,last,e1,e2,e3,e4,show (2:Int)=1+1 by decide,Int.one_mul,
      Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have p : T x x x = T y y y*m^3+3*T y y z*m*m*l+3*T y z z*m*l*l+T z z z*l^3 := by
    simp only [lin,mid,last,e1,e2,e3,e4,show (3:Int)=1+1+1 by decide,
      Int.pow_succ,Int.pow_zero,Int.one_mul,Int.add_mul,Int.mul_add,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  rw [f,g,p] at h
  rw [Int.pow_succ _ 1,Int.pow_succ _ 0,Int.pow_zero,Int.one_mul]
  exact h
end Minc.Stable
