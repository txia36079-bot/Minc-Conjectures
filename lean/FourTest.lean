import FourNorm
import SchurCS

namespace Minc.Kernel
open Cubic

private theorem square_upper {x y : Int} (hy : 0 < y) (h : x*x ≤ y*y) : x ≤ y := by
  apply Int.le_of_not_gt
  intro lt
  have l := Int.mul_lt_mul_of_pos_left lt hy
  have r := Int.mul_lt_mul_of_pos_right lt (Int.lt_trans hy lt)
  omega

theorem four_test_scalar (G V M X W : Int) (hg : 0 < G) (hv : 0 < V)
    (close : 16*M ≤ V*V) (nw : 0 ≤ W) (small : W ≤ 4*(G*G)*(V*V))
    (cs : X*X ≤ M*W) :
    let D := G*G*(V*V-M)
    0 < D ∧ bounded D (-G * X) ∧ bounded (8*D) (-W) := by
  intro D
  have gg := Int.mul_pos hg hg
  have vv := Int.mul_pos hv hv
  have pos := Int.mul_pos gg (show 0 < V*V-M by omega)
  have lo := Int.mul_le_mul_of_nonneg_left (show V*V ≤ (V*V-M)+(V*V-M) by omega)
    (Int.le_of_lt gg)
  rw [Int.mul_add] at lo
  have hi := Int.mul_le_mul_of_nonneg_right close nw
  have si := Int.mul_le_mul_of_nonneg_left small (Int.le_of_lt vv)
  have sq : (X+X)*(X+X) ≤ (G*(V*V))*(G*(V*V)) := by
    rw [show V*V * (4*(G*G)*(V*V)) = 4*((G*(V*V))*(G*(V*V))) by ac_rfl] at si
    rw [Int.mul_assoc 16 M W] at hi
    simp only [Int.add_mul,Int.mul_add]
    omega
  have pv := Int.mul_pos hg vv
  have ux := square_upper pv sq
  have lx := square_upper (x := -(X+X)) pv (by
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using sq)
  have u := Int.mul_le_mul_of_nonneg_left ux (Int.le_of_lt hg)
  have l := Int.mul_le_mul_of_nonneg_left lx (Int.le_of_lt hg)
  rw [Int.mul_add, ← Int.mul_assoc G G] at u
  rw [Int.mul_neg, Int.mul_add, ← Int.mul_assoc G G] at l
  rw [Int.mul_assoc 4] at small
  rw [Int.neg_mul]
  unfold bounded D
  omega

variable {n : Nat} (A : Matrix n) (u s t v i : Fin n)

/-- The coefficients needed for a cubic test at the normalized row a.
Only the closeness of A_v and the size of w in M_t enter as estimates. -/
theorem four_test (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t)
    (ht : 0 < gNum A u s t i) (hv : 0 < gNum A u s v i)
    (close : 16 * schur A u s t i (row A v) (row A v) ≤ gNum A u s v i * gNum A u s v i)
    (w : Fin n → Int) (hw : four A u s t v i (row A v) (row A t) w = 0)
    (small : schur A u s t i w w ≤
      4 * (gNum A u s t i * gNum A u s t i) * (gNum A u s v i * gNum A u s v i)) :
    let L := four A u s t v i
    let a := normRow A u s t v i
    0 < L a a a ∧ bounded (L a a a) (L a a w) ∧ bounded (8 * L a a a) (L a w w) := by
  dsimp only
  rw [four_aaa A u s t v i htu hts hvu hvs hvt, four_aaw A u s t v i hvu hvs hvt w hw,
    four_aww A u s t v i hvu hvs hvt w hw]
  have ps := schur_nonneg A u s t i hus htu hts
  exact four_test_scalar _ _ _ _ _ ht hv close (ps w) small
    (Schur.cauchy (form A u s t i) (row A t) ps (row A v) w)

end Minc.Kernel
