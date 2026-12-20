import Cancellation
import OverlapBound
import Positive

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u s i : Fin n} {e : Int}

/-- Support deviation at most e/P, with no division by P. -/
def SupportBand (A : Matrix n) (k : Nat) (e : Int) : Prop :=
  ∀ u i, 0 < A u i →
    (per A : Int) - e ≤ (k : Int) * minor A [u] [i] ∧
      (k : Int) * minor A [u] [i] ≤ (per A : Int) + e

private theorem small_minor (k P e c : Int)
    (hk : 0 < k) (hp : 0 < P) (nn : 0 ≤ e) (width : 1000*e ≤ P)
    (floor : P*P ≤ k*(e*e)) (cap : k*c ≤ P+e) : c ≤ 2*e := by
  have ke : P ≤ k*e := by
    apply Int.le_of_mul_le_mul_right _ hp
    rw [Int.mul_assoc]
    exact Int.le_trans floor (Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul_of_nonneg_left (show e ≤ P by omega) nn) (Int.le_of_lt hk))
  apply Int.le_of_mul_le_mul_left _ hk
  rw [Int.mul_left_comm k 2]
  omega

theorem shared_lower (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (nn : 0 ≤ e) (width : 1000*e ≤ (per A : Int))
    (floor : (per A : Int)*per A ≤ (k : Int)*(e*e)) (supp : SupportBand A k e)
    (hu : 0 < A u i) (hs : 0 < A s i) :
    (per A : Int) - 6*e ≤ (overlapNum A u s : Int) := by
  by_cases hus : u = s
  · subst s
    have diag : overlapNum A u u = per A := (laplace_row A u).symm
    rw [diag]
    omega
  have bound := small_minor k (per A) e (minor A [u] [i]) (by omega)
    (Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))) nn width floor (supp u i hu).2
  have a := (supp u i hu).1
  have b := (supp s i hs).2
  have swap := Int.ofNat_le.mpr (averaged_swap A u s i hm (by omega) hus hu)
  simp only [Int.natCast_add, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl,
    Int.mul_comm _ (k : Int)] at swap
  omega

private theorem opposite_upper (P e d f : Int) (hp : 0 < P) (nn : 0 ≤ e)
    (width : 1000*e ≤ P) (lower : P-6*e ≤ f) (curv : d*f ≤ P*P) :
    d ≤ P+10*e := by
  have pos : 0 < f := by omega
  apply Int.le_of_mul_le_mul_right _ pos
  have hi := Int.mul_le_mul_of_nonneg_left lower (by omega : 0 ≤ P+10*e)
  have sq := Int.mul_nonneg nn nn
  have es := Int.mul_le_mul_of_nonneg_left width nn
  rw [Int.mul_left_comm e 1000] at es
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_left_comm P 6, Int.mul_comm P e,
    Int.mul_assoc 10, Int.mul_assoc 10, Int.mul_left_comm e 6] at hi
  omega

/-- A shared positive column suffices to control overlaps in both directions. -/
theorem shared_band (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (nn : 0 ≤ e) (width : 1000*e ≤ (per A : Int))
    (floor : (per A : Int)*per A ≤ (k : Int)*(e*e)) (supp : SupportBand A k e)
    (hu : 0 < A u i) (hs : 0 < A s i) : InBand A (10*e) u s := by
  have lo := shared_lower hm hk budget nn width floor supp hu hs
  unfold InBand
  by_cases hus : u = s
  · subst s
    have diag : overlapNum A u u = per A := (laplace_row A u).symm
    rw [diag]
    omega
  have rev := shared_lower hm hk budget nn width floor supp hs hu
  have curv := gap_nonneg A u s hus
  unfold gapNum at curv
  have hi := opposite_upper (per A) e (overlapNum A u s) (overlapNum A s u)
    (Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))) nn width rev (by omega)
  omega

end Minc
