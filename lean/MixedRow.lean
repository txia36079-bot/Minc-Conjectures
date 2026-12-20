import RawPSD
import LocalBands
import GapScale

namespace Minc.Raw
open Kernel
variable {n k q : Nat} {A : Matrix n} {e : Int} {u s i : Fin n}

private theorem diagonal_cap (P m U V : Int) (hp : 0 < P) (mm : 0 ≤ m)
    (hu : 0 ≤ U) (le : U ≤ 2*P)
    (h : P*P*V ≤ 400*(m*m)*(U*U)) : V ≤ 40*m*(40*m) := by
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hp hp)
  have sq := Int.mul_le_mul le le hu (by omega)
  have pos := Int.mul_nonneg (by decide : (0:Int) ≤ 400) (Int.mul_nonneg mm mm)
  apply Int.le_trans h
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left sq pos)
  rw [show 400*(m*m)*(2*P*(2*P)) = (400*2*2)*(P*P*(m*m)) by ac_rfl,
    show (400*2*2:Int) = 40*40 by decide]
  rw [show P*P*(40*m*(40*m)) = 40*40*(P*P*(m*m)) by ac_rfl]
  exact Int.le_refl _

private theorem upper_root (x b : Int) (hb : 0 ≤ b) (h : x*x ≤ b*b) : x ≤ b := by
  apply Int.le_of_not_gt
  intro bad
  have a := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt bad) hb
  have c := Int.mul_lt_mul_of_pos_left bad (Int.lt_of_le_of_lt hb bad)
  omega

theorem mixed_row_diag (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (hus : u ≠ s) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (close : ColumnClose A e u s i) (t : Fin n) (ht : 0 < A t i) :
    M A u s (row A t) (row A t) ≤ 40*(1000*e)*(40*(1000*e)) := by
  obtain ⟨band,bands⟩ := local_bands hus hm hk budget nn width floor supp close
  by_cases hu : t = u
  · subst t
    have hf : (per A:Int)*per A ≤ (k:Int)*((1000*e)*(1000*e)) :=
      Int.le_trans floor (Int.mul_le_mul_of_nonneg_left
        (Int.mul_le_mul (by omega) (by omega) nn (by omega)) (Int.ofNat_nonneg _))
    rw [M, schur_gap A u s hus]
    apply Int.le_trans (gap_scale hm budget hus (by omega) (by omega) hf band)
    exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  by_cases hs : t = s
  · subst t
    rw [M, Schur.kernel]
    exact Int.mul_nonneg (by omega) (by omega)
  have edge := bands t (rest_mem hu hs) ht
  have err := edge.background_error hm hk budget
  rw [edge.overlap_H] at err
  have lo := edge.b
  unfold InBand at lo
  exact diagonal_cap _ _ _ _ (Int.ofNat_pos.mpr (per_pos A hm.1 (by omega)))
    (by omega) (Int.ofNat_nonneg _) (by omega) err

theorem mixed_row (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (hus : u ≠ s) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (close : ColumnClose A e u s i) (y : Fin n → Int) (g : Int)
    (hg : 0 ≤ g) (hy : M A u s y y ≤ g*g) (t : Fin n) (ht : 0 < A t i) :
    -(40*(1000*e)*g) ≤ M A u s (row A t) y ∧
    M A u s (row A t) y ≤ 40*(1000*e)*g := by
  have diag := mixed_row_diag hm hk budget hus nn width floor supp close t ht
  have nonneg : 0 ≤ 40*(1000*e) := by omega
  have sq := Int.le_trans (M_cauchy A u s hm hk budget hus (row A t) y)
    (Int.mul_le_mul diag hy (M_psd A u s hm hk budget hus y) (Int.mul_nonneg nonneg nonneg))
  rw [show 40*(1000*e)*(40*(1000*e))*(g*g) = 40*(1000*e)*g*(40*(1000*e)*g) by ac_rfl] at sq
  have pos := Int.mul_nonneg nonneg hg
  have neg := upper_root (-(M A u s (row A t) y)) _ pos
    (by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]; exact sq)
  exact ⟨by omega, upper_root _ _ pos sq⟩

end Minc.Raw
