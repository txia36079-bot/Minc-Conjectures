import ColumnCost
import RawGram
import RowMass
import RawPSD

namespace Minc.Raw
open Average Kernel
variable {n k q : Nat} {A : Matrix n} {e : Int} {u s : Fin n}

private theorem gram_weighted (xs : List (Fin n)) (z f : Fin n → Int) (C : Int)
    (h : ∀ i, z i ≠ 0 → -C ≤ f i ∧ f i ≤ C) :
    let B := total xs (fun i => ((z i).natAbs : Int))*C;
    -B ≤ total xs (fun i => z i*f i) ∧ total xs (fun i => z i*f i) ≤ B := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    have bound : -((z i).natAbs * C : Int) ≤ z i*f i ∧ z i*f i ≤ (z i).natAbs * C := by
      by_cases eq : z i = 0
      · simp [eq]
      have t := h i eq
      by_cases sign : 0 ≤ z i
      · rw [Int.natAbs_of_nonneg sign,← Int.mul_neg]
        exact ⟨Int.mul_le_mul_of_nonneg_left t.1 sign,Int.mul_le_mul_of_nonneg_left t.2 sign⟩
      · have p : 0 ≤ -z i := by omega
        have l := Int.mul_le_mul_of_nonneg_left t.1 p
        have r := Int.mul_le_mul_of_nonneg_left t.2 p
        rw [show ((z i).natAbs : Int) = -z i by omega]
        simp only [Int.neg_mul, Int.mul_neg] at l r ⊢
        omega
    simp only [total,List.map_cons,List.sum_cons,Int.add_mul] at ih ⊢
    omega

theorem gram_z (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (near : ∀ j, 0 < A u j ∨ 0 < A s j → ColumnClose A e u s j) :
    M A u s (gram A (rowDiff A u s)) (gram A (rowDiff A u s)) ≤
      (80000*(k:Int)*k*e)*(80000*(k:Int)*k*e) := by
  let C := 1600000000*(k:Int)*k*e*e
  let z := rowDiff A u s
  let xs := List.finRange n
  let L := total xs (fun i => ((z i).natAbs : Int))
  have cap (i : Fin n) (hi : z i ≠ 0) : M A u s (col A i) (col A i) ≤ C := by
    unfold z rowDiff at hi
    exact column_cost hus hm hk budget nn width floor supp (near i (by omega))
  have pk := Int.ofNat_nonneg k
  have pc : 0 ≤ C := Int.mul_nonneg (Int.mul_nonneg
    (Int.mul_nonneg (Int.mul_nonneg (by decide) pk) pk) nn) nn
  have ps := M_psd A u s hm hk budget hus
  have pair (i : Fin n) (hi : z i ≠ 0) (j : Fin n) (hj : z j ≠ 0) :
      -C ≤ M A u s (col A i) (col A j) ∧ M A u s (col A i) (col A j) ≤ C := by
    have sq := Int.le_trans (M_cauchy A u s hm hk budget hus (col A i) (col A j))
      (Int.mul_le_mul (cap i hi) (cap j hj) (ps _) pc)
    have ub (x : Int) (h : x*x ≤ C*C) : x ≤ C := by
      apply Int.le_of_not_gt
      intro bad
      have r := Int.mul_lt_mul_of_pos_left bad (Int.lt_of_le_of_lt pc bad)
      have l := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt bad) pc
      omega
    have l := ub (-(M A u s (col A i) (col A j))) (by rw [Int.neg_mul_neg]; exact sq)
    exact ⟨by omega,ub _ sq⟩
  have inner (i : Fin n) (hi : z i ≠ 0) :
      -(L*C) ≤ M A u s (col A i) (gram A z) ∧ M A u s (col A i) (gram A z) ≤ L*C := by
    rw [show gram A z = _ from funext (gram_col A z)]
    unfold M
    rw [Schur.M_sum_right]
    exact gram_weighted xs z (fun j => M A u s (col A i) (col A j)) C (pair i hi)
  have outer : M A u s (gram A z) (gram A z) ≤ L*(L*C) := by
    have h := (gram_weighted xs z (fun i => M A u s (col A i) (gram A z)) (L*C) inner).2
    simpa only [M, ← Schur.M_sum, show (fun j => total xs (fun i => z i * col A i j)) =
      gram A z from (funext (gram_col A z)).symm] using h
  have mass : L ≤ 2*(k:Int) := row_mass_abs A u s hm.1
  have pl : 0 ≤ L := by
    unfold L xs z
    rw [row_mass_eq A u s hm.1]
    exact Int.mul_nonneg (by decide) (row_mass A u s hm.1).1
  apply Int.le_trans outer
  rw [← Int.mul_assoc L L]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.mul_self_le_mul_self pl mass) pc)
  unfold C
  rw [show (1600000000:Int) = 40000*40000 by decide, show (80000:Int) = 2*40000 by decide]
  have goal : 2*(k:Int)*(2*k)*(40000*40000*k*k*e*e) = (2*40000*k*k*e)*(2*40000*k*k*e) := by ac_rfl
  rw [goal]; exact Int.le_refl _

end Minc.Raw
