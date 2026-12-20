import WeightedResidual
import RestError
import MixedRow

namespace Minc.Raw
open Average Kernel

private theorem combine_column (N k a P m U g K L J Y : Int)
    (hp : 0 < P) (hu : 0 < U) (nn : 0 ≤ m) (hg : 0 ≤ g)
    (cap : P*a ≤ k*m) (mass : N ≤ k)
    (r : -(N*(10000*m*U*(40*m*g))) ≤ P*(K*L-U*Y) ∧
      P*(K*L-U*Y) ≤ N*(10000*m*U*(40*m*g)))
    (edge : -(a*(40*m*g)) ≤ J-Y ∧ J-Y ≤ a*(40*m*g)) :
    -(400040*k*m*m*U*g) ≤ P*(K*L-U*J) ∧ P*(K*L-U*J) ≤ 400040*k*m*m*U*g := by
  have pos := Int.mul_nonneg (show 0 ≤ 40*m by omega) hg
  have n := Int.mul_le_mul_of_nonneg_right mass
    (Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ 10000*m by omega) (Int.le_of_lt hu)) pos)
  have c := Int.mul_le_mul_of_nonneg_right cap (Int.mul_nonneg (Int.le_of_lt hu) pos)
  have p := Int.le_of_lt (Int.mul_pos hp hu)
  have lo := Int.mul_le_mul_of_nonneg_left edge.1 p
  have hi := Int.mul_le_mul_of_nonneg_left edge.2 p
  rw [Int.mul_neg] at lo
  rw [show P*a*(U*(40*m*g)) = P*U*(a*(40*m*g)) by ac_rfl,
      show k*m*(U*(40*m*g)) = 40*(k*m*m*U*g) by ac_rfl] at c
  rw [show k*(10000*m*U*(40*m*g)) = 400000*(k*m*m*U*g) by
    rw [show (400000:Int) = 10000*40 by decide]; ac_rfl] at n
  rw [show 400040*k*m*m*U*g = 400040*(k*m*m*U*g) by ac_rfl,
    show P*(K*L-U*J) = P*(K*L-U*Y)-P*U*(J-Y) by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub (P*U), ← Int.mul_assoc P U, ← Int.mul_assoc P U]
      omega]
  omega

variable {n k : Nat} {A : Matrix n} {u s : Fin n}

/-- Compare the mean contraction with that of the entire Gram column.
The missing two rows contribute at most the final 40 in the constant. -/
theorem column_residual (ha : Regular A k) (hus : u ≠ s) (i : Fin n)
    (P m c U g : Int) (b y : Fin n → Int)
    (hp : 0 < P) (hu : 0 < U) (nn : 0 ≤ m) (hg : 0 ≤ g)
    (cap : P*((A u i:Int)+A s i) ≤ (k:Int)*m)
    (h : ∀ t ∈ rest u s, 0 < A t i →
      -(10000*m*U) ≤ P*((k:Int)*k*c*b t*b t-U) ∧ P*((k:Int)*k*c*b t*b t-U) ≤ 10000*m*U)
    (hf : ∀ t, 0 < A t i →
      -(40*m*g) ≤ M A u s (row A t) y ∧ M A u s (row A t) y ≤ 40*m*g) :
    let L := M A u s (meanNumerator A u s i b) y
    let J := M A u s (col A i) y;
    -(400040*(k:Int)*m*m*U*g) ≤ P*((k:Int)*k*c*L-U*J) ∧
      P*((k:Int)*k*c*L-U*J) ≤ 400040*(k:Int)*m*m*U*g := by
  intro L J
  let f := fun t => M A u s (row A t) y
  have l : L = total (rest u s) (fun t => (A t i:Int)*b t*b t*f t) :=
    Schur.M_sum (background A u s) (row A s) (rest u s)
      (fun t => (A t i:Int)*b t*b t) (row A) y
  have j : J = total (List.finRange n) (fun t => (A t i:Int)*f t) :=
    Schur.M_sum (background A u s) (row A s) (List.finRange n)
      (fun t => (A t i:Int)) (row A) y
  rw [l,j]
  exact combine_column _ _ _ _ _ _ _ _ _ _ _ hp hu nn hg cap
    (Int.ofNat_le.mpr (rest_upper ha u s i))
    (weighted_residual (rest u s) (fun t => A t i) b f P ((k:Int)*k*c) U (10000*m*U)
      (40*m*g) h hf)
    (rest_error ha hus i f (40*m*g) (Int.mul_nonneg (by omega) hg) hf)

end Minc.Raw
