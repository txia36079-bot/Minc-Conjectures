import RawEnergy

namespace Minc.Raw
open Average Kernel
variable {n k q : Nat} (A : Matrix n) (u s : Fin n)

theorem M_symm (x y : Fin n → Int) : M A u s x y = M A u s y x :=
  Schur.M_symm _ _ x y

theorem M_rowDiff (x : Fin n → Int) :
    M A u s (rowDiff A u s) x = M A u s (row A u) x := by
  have e : rowDiff A u s = Schur.diff 1 1 (row A u) (row A s) := by
    funext j
    simp [rowDiff,Schur.diff,row]
  unfold M
  rw [e,Schur.M_lin,Schur.M_symm _ _ (row A s) x,Schur.kernel]
  simp

theorem M_gap (hus : u ≠ s) :
    M A u s (rowDiff A u s) (rowDiff A u s) = gapNum A u s := by
  rw [M_rowDiff, M_symm, M_rowDiff]
  exact schur_gap A u s hus

theorem M_psd (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (hus : u ≠ s) (x : Fin n → Int) :
    0 ≤ M A u s x x := by
  have len : (List.finRange n).length = (rest u s).length + 2 := by
    rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm]
    exact two_length u s hus
  exact Int.sub_nonneg_of_le (Hessian.reverse A (rest u s) (List.finRange n)
    (range_nd n) len (row A s) x (background_positive A u s hm hk budget hus))

theorem M_cauchy (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (hus : u ≠ s) (x y : Fin n → Int) :
    M A u s x y * M A u s x y ≤ M A u s x x * M A u s y y :=
  Schur.cauchy (background A u s) (row A s) (M_psd A u s hm hk budget hus) x y

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))

theorem dot_nonneg (x : Fin n → Int) : 0 ≤ dot x x := by
  unfold dot
  generalize List.finRange n = xs
  induction xs with
  | nil => exact Int.le_refl _
  | cons j xs ih => exact Int.add_nonneg (sq _) ih

private theorem pair_squares (xs : List (Fin n)) (x y : Fin n → Int) (a b : Int) :
    (a*b)*(total xs (fun j => x j*y j)) + (a*b)*(total xs (fun j => x j*y j)) ≤
    (a*a)*(total xs (fun j => y j*y j)) + (b*b)*(total xs (fun j => x j*x j)) := by
  induction xs with
  | nil => simp [total]
  | cons j xs ih =>
    have h := sq (a*y j - b*x j)
    simp only [total,List.map_cons,List.sum_cons,Int.mul_add,Int.sub_mul,
      Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at h ih ⊢
    omega

theorem dot_cauchy (x y : Fin n → Int) : dot x y * dot x y ≤ dot x x * dot y y := by
  unfold dot
  generalize List.finRange n = xs
  induction xs with
  | nil => exact Int.le_refl _
  | cons j xs ih =>
    have h := pair_squares xs x y (x j) (y j)
    simp only [total,List.map_cons,List.sum_cons,Int.add_mul,Int.mul_add,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at h ih ⊢
    omega

end Minc.Raw
