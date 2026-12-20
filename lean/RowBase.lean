import BackgroundEntries
import OverlapBound

namespace Minc.Kernel
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {e : Int}

theorem row_base (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*2 ≤ k)
    (hus : u ≠ s) (us : InBand A e u s) (su : InBand A e s u) (_nn : 0 ≤ e)
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) :
    let d := Schur.diff 1 1 (row A u) (row A s)
    (-e ≤ H A u s (row A u) d ∧ H A u s (row A u) d ≤ e) ∧
    (-e ≤ H A u s (row A s) d ∧ H A u s (row A s) d ≤ e) ∧
    (per A:Int)*(-H A u s d d) ≤ 2*e*e := by
  intro d
  let B := background A u s
  have dx (x) : H A u s d x = H A u s (row A u) x - H A u s (row A s) x := by
    simpa only [Int.one_mul] using B.lin 1 1 (row A u) (row A s) x
  have du : H A u s (row A u) d = (overlapNum A s u:Int)-per A := by
    exact (B.symm _ _).trans ((dx _).trans (by rw [background_uu A u s hus,background_su A u s hus]))
  have ds : H A u s (row A s) d = (per A:Int)-overlapNum A u s := by
    have eq : H A u s (row A u) (row A s) = (per A:Int) :=
      (B.symm _ _).trans (background_su A u s hus)
    exact (B.symm _ _).trans ((dx _).trans (by rw [eq,background_ss A u s hus]))
  rw [dx d,du,ds]
  unfold InBand at us su
  refine ⟨su, by omega, ?_⟩
  have h := Int.ofNat_le.mpr (overlap_lower_sum A u s hm budget hus)
  simp only [Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int)=2 from rfl] at h
  have t := Int.mul_le_mul_of_nonneg_left h (Int.ofNat_nonneg (per A))
  apply Int.le_of_mul_le_mul_left _ (show 0 < (k:Int) by omega)
  rw [Int.mul_left_comm (k:Int) (per A:Int),Int.mul_assoc 2,Int.mul_left_comm (k:Int) 2]
  simp only [Int.mul_neg,Int.mul_sub,Int.mul_add,Int.mul_left_comm _ 2] at t ⊢
  omega
end Minc.Kernel
