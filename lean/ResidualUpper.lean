import Std

namespace Minc

/-- The directed upper bound from the linear estimate and the square error. -/
theorem residual_upper (P m U D V k : Int) (hm : m < P) (hk : 0 ≤ k)
    (hd : P-m ≤ D) (sq : (U-D)*(U-D) ≤ 4*(m*m))
    (lin : k*((P-m)*(2*U-D-V)) ≤ 41*(k*(m*m)) + 54*((P-m)*P)) :
    k*((P-m)*(U*U-V*D)) ≤ D*(45*(k*(m*m))+54*((P-m)*P)) := by
  have pm : 0 ≤ P - m := by omega
  have dp : 0 ≤ D := by omega
  have mm : 0 ≤ m*m := by
    by_cases h : 0 ≤ m
    · exact Int.mul_nonneg h h
    · have z : 0 ≤ -m := by omega
      simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg z z
  have lin' := Int.mul_le_mul_of_nonneg_left lin dp
  have sq' := Int.mul_le_mul_of_nonneg_left sq pm
  have step := Int.mul_le_mul_of_nonneg_right hd
    (Int.mul_nonneg (show (0 : Int) ≤ 4 by decide) mm)
  have rem := Int.mul_le_mul_of_nonneg_left (Int.le_trans sq' step) hk
  have eq : U*U-V*D = D*(2*U-D-V) + (U-D)*(U-D) := by
    rw [show (2 : Int) = 1+1 by decide]
    simp only [Int.add_mul,Int.one_mul,Int.mul_one,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_comm]
    omega
  rw [eq,Int.mul_add,Int.mul_add,show (45 : Int) = 41 + 4 by decide,Int.add_mul]
  apply Int.le_trans _ (show D*(41*(k*(m*m)) + 54*((P-m)*P)) + D*(4*(k*(m*m))) ≤
      D*(41*(k*(m*m)) + 4*(k*(m*m)) + 54*((P-m)*P)) by
    simp only [Int.mul_add]; omega)
  apply Int.add_le_add
  · rw [Int.mul_left_comm (P-m) D,Int.mul_left_comm k D]
    exact lin'
  · rw [Int.mul_left_comm k D,Int.mul_left_comm k 4] at rem
    exact rem

end Minc
