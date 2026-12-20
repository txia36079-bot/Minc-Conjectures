import PathDrift

namespace Minc.Path
open Grid Kernel
variable {n : Nat} (A : Matrix n)

private theorem fac (l : List (Fin n)) (k : Int) (f : Fin n → Int) :
    k*(l.map f).sum = (l.map fun i => k*f i).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,Int.mul_add,ih]

theorem value_scale (B C : Matrix n) (N : Nat) (hs : ∀ a b, C a b = N*B a b)
    (i : Index n) : value A C i = (N:Int)^degree i * value A B i := by
  cases i with
  | mass =>
    simp only [value,degree,per,expand_scale B C N hs,List.length_finRange,
      Int.natCast_mul,Int.natCast_pow]
  | grad a u v =>
    simp only [value,degree,gradient,first_erase,expand_scale B C N hs,
      Int.natCast_mul,Int.natCast_pow]
    rw [fac]
    congr 2
    funext j
    rw [Int.mul_left_comm]
  | form a b u v =>
    simp only [value,degree,H,Hessian.form]
    rw [Int.mul_left_comm ((N:Int)^_),fac _ ((N:Int)^_)]
    congr 3
    funext j
    rw [fac]
    congr 2
    funext l
    by_cases e : j = l
    · simp [Hessian.weight,e]
    simp only [Hessian.weight,if_neg e,expand_scale B C N hs,Int.natCast_mul,Int.natCast_pow]
    rw [Int.mul_left_comm]

variable (U V : List (Fin n)) (N : Nat)

theorem end_value (i : Index n) :
    value A (meanPath A U V N N) i = (N:Int)^degree i * value A (meanPath A U V 1 1) i := by
  apply value_scale
  intro a b
  by_cases hu : a ∈ U
  · simp [meanPath,hu]
  by_cases hv : a ∈ V
  · simp [meanPath,hu,hv]
  simp [meanPath,hu,hv,Nat.mul_assoc]

theorem drift_end {e r T : Int} (hn : 0 < N)
    (h : Drift A (meanPath A U V N N) U V e r T ((N:Int)*U.length)) :
    Drift A (meanPath A U V 1 1) U V e r T U.length := by
  have pow (m : Nat) : ((N:Int)*U.length)^m = (N:Int)^m*(U.length:Int)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Int.pow_succ,ih,Int.pow_succ,Int.pow_succ]; ac_rfl
  intro i hi
  have b := h i hi
  rw [end_value,pow,Int.mul_assoc ((N:Int)^_),← Int.mul_sub,
    Int.mul_left_comm T,Int.mul_left_comm (scale A U V e r i)] at b
  have p : 0 < (N:Int)^degree i := Int.pow_pos (Int.ofNat_pos.mpr hn)
  constructor
  · apply Int.le_of_mul_le_mul_left _ p
    rw [Int.mul_neg]
    exact b.1
  · exact Int.le_of_mul_le_mul_left b.2 p

end Minc.Path
