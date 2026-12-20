import GridSplit

namespace Minc
open Kernel
variable {n : Nat} (A : Matrix n)

theorem expand_scale (B : Matrix n) (c : Nat) (h : ∀ i j, B i j = c*A i j)
    (rs cs : List (Fin n)) : expand B rs cs = c^rs.length * expand A rs cs := by
  have fac (l : List (Fin n)) (k : Nat) (f : Fin n → Nat) :
      k*(l.map f).sum = (l.map fun i => k*f i).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
  induction rs generalizing cs with
  | nil => simp [expand]
  | cons r rs ih =>
    rw [expand,expand,fac,List.length_cons,Nat.pow_succ]
    congr 2
    funext i
    rw [h,ih]
    ac_rfl

private theorem fac (l : List (Fin n)) (k : Int) (f : Fin n → Int) :
    k*(l.map f).sum = (l.map fun i => k*f i).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,Int.mul_add,ih]

variable (U V : List (Fin n)) (N : Nat) (size : U.length = V.length)
include size

theorem per_start :
    per (meanPath A U V N 0) = (N*U.length)^n * per A := by
  unfold per
  rw [expand_scale A _ _ (meanPath_start A N size),List.length_finRange]

theorem gradient_start (s : Fin n) (d : Fin n → Int) :
    gradient (meanPath A U V N 0) s d = ((N:Int)*U.length)^(n-1)*gradient A s d := by
  unfold gradient
  rw [fac]
  congr 2
  funext i
  rw [first_erase,first_erase,expand_scale A _ _ (meanPath_start A N size),
    List.length_erase_of_mem (Laplace.member s),List.length_finRange,
    Int.natCast_mul,Int.natCast_pow,Int.natCast_mul,Int.mul_left_comm]

theorem hessian_start (s j : Fin n) (hsj : s ≠ j) (x y : Fin n → Int) :
    H (meanPath A U V N 0) s j x y = ((N:Int)*U.length)^(n-2)*H A s j x y := by
  have len : (rest s j).length = n-2 := by
    have h := two_length s j hsj
    rw [List.length_finRange,double_erase] at h
    unfold rest
    omega
  unfold H Hessian.form
  rw [fac]
  congr 2
  funext i
  rw [fac]
  congr 2
  funext l
  by_cases e : i = l
  · simp [Hessian.weight,e]
  simp only [Hessian.weight,if_neg e,expand_scale A _ _ (meanPath_start A N size),
    len,Int.natCast_mul,Int.natCast_pow]
  rw [Int.mul_left_comm]

end Minc
