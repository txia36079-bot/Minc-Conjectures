import RawDifference
import RowMass

namespace Minc.Raw
open Average Kernel
variable {n k : Nat} {A : Matrix n}

theorem row_entry_bound (_ha : Regular A k) (l : Int) (_hl : 0 ≤ l)
    (cap : ∀ t j, (A t j:Int) ≤ l) (u s j : Fin n) :
    -l ≤ rowDiff A u s j ∧ rowDiff A u s j ≤ l := by
  unfold rowDiff
  have := cap u j
  have := cap s j
  omega

theorem col_entry (ha : Regular A k) (l : Int)
    (cap : ∀ t j, (A t j:Int) ≤ l) (i j : Fin n) :
    0 ≤ col A i j ∧ col A i j ≤ (k:Int)*l := by
  have aux (xs : List (Fin n)) :
      let X := total xs (fun t => row A t i * row A t j)
      0 ≤ X ∧ X ≤ ((xs.map fun t => A t i).sum : Int)*l := by
    induction xs with
    | nil => simp [total]
    | cons t xs ih =>
      have up := Int.mul_le_mul_of_nonneg_left (cap t j) (Int.ofNat_nonneg (A t i))
      have lo := Int.mul_nonneg (Int.ofNat_nonneg (A t i)) (Int.ofNat_nonneg (A t j))
      simp only [total,row,List.map_cons,List.sum_cons,Int.natCast_add,Int.add_mul] at ih ⊢
      omega
  simpa only [ha.2 i,col] using aux (List.finRange n)

theorem gram_test_entry (ha : Regular A k) (l : Int) (_hl : 0 ≤ l)
    (cap : ∀ t j, (A t j:Int) ≤ l) (i a j : Fin n) :
    -(2*(k:Int)*l) ≤ gram A (test i a) j ∧ gram A (test i a) j ≤ 2*(k:Int)*l := by
  rw [gram_test,Int.mul_assoc 2]
  have := col_entry ha l cap i j
  have := col_entry ha l cap a j
  omega

private theorem sum_abs (xs : List (Fin n)) (x y : Fin n → Int) (B : Int)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ B) :
    let b := total xs (fun i => ((x i).natAbs : Int))*B
    let a := total xs (fun i => x i * y i);
    -b ≤ a ∧ a ≤ b := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    have lower := Int.mul_le_mul_of_nonneg_right
      (show -((x i).natAbs : Int) ≤ x i by omega) (hy i).1
    have upper := Int.mul_le_mul_of_nonneg_right
      (show x i ≤ ((x i).natAbs : Int) by omega) (hy i).1
    have bound := Int.mul_le_mul_of_nonneg_left (hy i).2 (Int.ofNat_nonneg (x i).natAbs)
    rw [Int.neg_mul] at lower
    simp only [total,List.map_cons,List.sum_cons,Int.add_mul] at ih ⊢
    omega

theorem gram_row_entry (ha : Regular A k) (l : Int) (hl : 0 ≤ l)
    (cap : ∀ t j, (A t j:Int) ≤ l) (u s j : Fin n) :
    -(2*(k:Int)*k*l) ≤ gram A (rowDiff A u s) j ∧ gram A (rowDiff A u s) j ≤ 2*(k:Int)*k*l := by
  have h := sum_abs (List.finRange n) (rowDiff A u s) (fun i => col A i j)
    ((k:Int)*l) (fun i => col_entry ha l cap i j)
  have bound := Int.mul_le_mul_of_nonneg_right (row_mass_abs A u s ha)
    (Int.mul_nonneg (Int.ofNat_nonneg k) hl)
  rw [gram_col,Int.mul_assoc (2*(k:Int))]
  dsimp only at h
  omega

end Minc.Raw
