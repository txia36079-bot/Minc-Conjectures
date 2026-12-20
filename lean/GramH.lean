import RawDifference
import RowMass
import ColumnDeviation

namespace Minc.Raw
open Average Kernel
variable {n k q : Nat} {A : Matrix n} {e : Int} {u s : Fin n}

/-- Subtract a common reference before taking absolute values. -/
private theorem centered (l : List (Fin n)) (x f : Fin n → Int) (C B : Int)
    (point : ∀ i, x i ≠ 0 → -B ≤ f i - C ∧ f i - C ≤ B) :
    let T := total l (fun i => x i * f i) - total l x * C
    let L := total l (fun i => ((x i).natAbs : Int)) * B;
    -L ≤ T ∧ T ≤ L := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    have hi : ((x i*(f i-C)).natAbs : Int) ≤ ((x i).natAbs : Int)*B := by
      by_cases z : x i = 0
      · simp [z]
      have := point i z
      rw [Int.natAbs_mul,Int.natCast_mul]
      exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_nonneg _)
    rw [Int.mul_sub] at hi
    simp only [total,List.map_cons,List.sum_cons,Int.add_mul] at ih ⊢
    omega

private theorem h_sub (x y : Fin n → Int) :
    H A u s (row A s) (Schur.diff 1 1 x y) =
      H A u s (row A s) x - H A u s (row A s) y := by
  let B := background A u s
  change B.K (row A s) (Schur.diff 1 1 x y) = B.K (row A s) x - B.K (row A s) y
  rw [B.symm, B.lin, B.symm x, B.symm y, Int.one_mul, Int.one_mul]

theorem row_h_diff (hus : u ≠ s) (band : InBand A e u s) :
    -e ≤ H A u s (row A s) (rowDiff A u s) ∧ H A u s (row A s) (rowDiff A u s) ≤ e := by
  have eq : rowDiff A u s = Schur.diff 1 1 (row A u) (row A s) := by
    funext i
    simp [Schur.diff,rowDiff,row]
  rw [eq,h_sub,background_su A u s hus,background_ss A u s hus]
  unfold InBand at band
  omega

theorem gram_h_diff (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (near : ∀ j, 0 < A u j ∨ 0 < A s j → ColumnClose A e u s j) :
    -(2000*(k:Int)*k*e) ≤ H A u s (row A s) (gram A (rowDiff A u s)) ∧
      H A u s (row A s) (gram A (rowDiff A u s)) ≤ 2000*(k:Int)*k*e := by
  let f := fun i => H A u s (row A s) (col A i)
  have est := centered (List.finRange n) (rowDiff A u s) f ((k:Int)*per A)
    ((k:Int)*(1000*e)) (fun i hi => column_deviation hus hm hk budget nn width floor supp
      (near i (by unfold rowDiff at hi; omega)))
  dsimp only at est
  rw [rowDiff_sum A u s hm.1, Int.zero_mul, Int.sub_zero] at est
  have mass := Int.mul_le_mul_of_nonneg_right (row_mass_abs A u s hm.1)
    (Int.mul_nonneg (Int.ofNat_nonneg k) (show 0 ≤ 1000*e by omega))
  rw [show 2*(k:Int)*(k*(1000*e)) = 2000*(k:Int)*k*e by
    rw [show (2000:Int) = 2*1000 by decide]; ac_rfl] at mass
  have eq : H A u s (row A s) (gram A (rowDiff A u s)) =
      total (List.finRange n) (fun i => rowDiff A u s i * f i) := by
    rw [funext (gram_col A (rowDiff A u s))]
    exact Schur.K_sum_right (background A u s) (List.finRange n) (rowDiff A u s) (col A) (row A s)
  rw [eq]
  exact ⟨Int.le_trans (Int.neg_le_neg mass) est.1,Int.le_trans est.2 mass⟩

theorem gram_h_test (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (near : ∀ j, 0 < A u j ∨ 0 < A s j → ColumnClose A e u s j)
    (i a : Fin n) (hi : 0 < A u i ∨ 0 < A s i) (ha : 0 < A u a ∨ 0 < A s a) :
    -(2000*(k:Int)*e) ≤ H A u s (row A s) (gram A (test i a)) ∧
      H A u s (row A s) (gram A (test i a)) ≤ 2000*(k:Int)*e := by
  have p := column_deviation hus hm hk budget nn width floor supp (near i hi)
  have r := column_deviation hus hm hk budget nn width floor supp (near a ha)
  have eq : gram A (test i a) = Schur.diff 1 1 (col A i) (col A a) := by
    funext j
    simp only [gram_test,Schur.diff,Int.one_mul]
  rw [eq,h_sub,show 2000*(k:Int)*e = 2*((k:Int)*(1000*e)) by
    rw [show (2000:Int) = 2*1000 by decide]; ac_rfl]
  omega

end Minc.Raw
