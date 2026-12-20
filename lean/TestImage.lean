import RawDifference

namespace Minc.Raw
open Kernel
variable {n k m : Nat} (A : Matrix n)

theorem image_test (i a t : Fin n) :
    image A (test i a) t = row A t i - row A t a := by
  have h := Hessian.sum_lin_int (List.finRange n) 1 1
    (fun l => unitZ i l * row A t l) (fun l => unitZ a l * row A t l)
  rw [unit_pick i _ (row A t) (range_nd n) (Laplace.member i),
      unit_pick a _ (row A t) (range_nd n) (Laplace.member a)] at h
  simpa only [image,dot,test,Schur.diff,Int.one_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_comm (row A t _),Average.total] using h

private theorem difference_square (x y M : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bx : x ≤ M) (by' : y ≤ M) : (x-y)*(x-y) ≤ x*M + y*M := by
  have xx := Int.mul_le_mul_of_nonneg_left bx hx
  have yy := Int.mul_le_mul_of_nonneg_left by' hy
  have xy := Int.mul_nonneg hx hy
  have yx := Int.mul_nonneg hy hx
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub]
  omega

theorem image_test_bound (ha : Regular A k) (cap : ∀ t j, A t j ≤ m) (i a : Fin n) :
    dot (image A (test i a)) (image A (test i a)) ≤ 2*(k:Int)*m := by
  have inner (l : List (Fin n)) :
      Average.total l (fun t => image A (test i a) t * image A (test i a) t) ≤
        ((l.map fun t => A t i).sum : Int)*m + ((l.map fun t => A t a).sum : Int)*m := by
    induction l with
    | nil => simp [Average.total]
    | cons t l ih =>
      have h := difference_square (A t i) (A t a) m (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
        (Int.ofNat_le.mpr (cap t i)) (Int.ofNat_le.mpr (cap t a))
      simp only [Average.total,List.map_cons,List.sum_cons,Int.natCast_add,Int.add_mul,
        image_test,row] at ih ⊢
      omega
  have h := inner (List.finRange n)
  rw [ha.2 i,ha.2 a] at h
  unfold dot
  rw [Int.mul_assoc]
  omega

end Minc.Raw
