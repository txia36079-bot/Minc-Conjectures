import RowLinear
import RowCSForm
import RowDiagonal
import RawPSD

namespace Minc.Kernel
variable {n k q : Nat} {A : Matrix n} {u s t : Fin n} {r : Int}

theorem row_test (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (hus : u ≠ s) (nn : 0 ≤ r) (width : 1000*r ≤ (per A:Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(r*r))
    (us : InBand A r u s) (ut : InBand A r u t) (su : InBand A r s u)
    (st : InBand A r s t) (tu : InBand A r t u) (ts : InBand A r t s)
    (d : Fin n → Int) (e L C : Int) (he : 0 ≤ e) (hL : 1 ≤ L) (hC : 1 ≤ C)
    (hx : -(L*e) ≤ H A u s (row A u) d ∧ H A u s (row A u) d ≤ L*e)
    (hz : (per A:Int)*(-H A u s d d) ≤ C*e*e) :
    let P := (per A:Int)
    let X := H A u s (row A t) (row A t)
    P ≤ 2*X ∧ X ≤ 2*P ∧
      -(10*(L+C))*e ≤ H A u s (row A t) d ∧ H A u s (row A t) d ≤ 10*(L+C)*e := by
  obtain ⟨lo,hi,gap⟩ := row_diagonal hm hk budget hus nn width floor us ut su st tu ts
  refine ⟨lo,hi,?_⟩
  have hp : 0 < (per A:Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have ps : ∀ v, 0 ≤ Schur.M (background A u s) (row A u) v v := by
    have eq : background A u s = background A s u := by
      unfold background
      rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm,
        show rest s u = ((List.finRange n).erase s).erase u from (double_erase s u).symm,
        List.erase_comm u s]
    rw [eq]
    exact Raw.M_psd A s u hm hk budget hus.symm
  unfold InBand at su st
  apply row_cs_form (background A u s) (row A u) (row A t) d ps (per A) r e L C
    hp nn width he hL hC _ _ _ _ _ _ hx hz
  · rw [background_eval,background_uu A u s hus]; omega
  · rw [background_eval,background_uu A u s hus]; omega
  · rw [background_eval,background_uu A u s hus]; omega
  · rw [background_eval,row_overlap A u s t hus]; omega
  · rw [background_eval,row_overlap A u s t hus]; omega
  · simpa only [Schur.M,background_eval,Int.pow_succ,Int.pow_zero,Int.one_mul] using gap

end Minc.Kernel
