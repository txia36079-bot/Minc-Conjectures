import PathConditions

namespace Minc.Path
open Grid
variable {n k q ℓ W : Nat} {A B : Matrix n} {U V : List (Fin n)}
  {e r T L c : Int}

private theorem weaken (t b x : Int) (ht : 1000 ≤ t) (h : bounded b (t*x)) :
    bounded b (2*x) := by
  unfold bounded at *
  by_cases p : 0 ≤ x
  · have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ t by omega) p
    omega
  have z := Int.mul_le_mul_of_nonneg_right (show 2 ≤ t by omega) (show 0 ≤ -x by omega)
  rw [Int.mul_neg,Int.mul_neg] at z
  omega

theorem Conditions.box_mass (_h : Conditions A U V k q ℓ W e r L)
    (drift : Drift A B U V e r T c) (ht : 1000 ≤ T) (_hc : 0 < c) :
    (per A:Int)*c^n ≤ 2*(per B:Int) ∧ 2*(per B:Int) ≤ 4*((per A:Int)*c^n) := by
  have h := weaken _ _ _ ht (drift .mass trivial)
  simp only [bounded,scale,value,degree,Int.mul_comm (c^n) (per A:Int)] at h
  omega

theorem Conditions.box (h : Conditions A U V k q ℓ W e r L)
    (drift : Drift A B U V e r T c) (ht : 1000 ≤ T) (hc : 0 < c)
    (i : Index n) (hi : valid (U++V) i) :
    bounded (10^34*scale A U V e r i*c^degree i) (value A B i) := by
  have z := weaken _ _ _ ht (drift i hi)
  have p : 0 ≤ c^degree i := Int.le_of_lt (Int.pow_pos hc)
  have a := Int.mul_le_mul_of_nonneg_right (h.initial i hi).1 p
  have b := Int.mul_le_mul_of_nonneg_right (h.initial i hi).2 p
  rw [Int.neg_mul,Int.mul_assoc,Int.mul_comm (value A A i)] at a
  rw [Int.mul_assoc (10^33),Int.mul_comm (value A A i)] at b
  rw [Int.mul_assoc]
  unfold bounded at *
  omega

end Minc.Path
