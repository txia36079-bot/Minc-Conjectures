import Compression
import SupportExtreme
import FifthSmall
import FloorScale
import FloorFifth

namespace Minc
set_option maxRecDepth 4096

/-- The remaining resampling claim, only on the large-deviation branch. -/
def ExtremeDescent : Prop :=
  ∀ q : Nat, 0 < q → ∃ K : Nat, 0 < K ∧ ∀ k n : Nat, K ≤ k → k ≤ n →
    ∀ A : Matrix n, LocalMinimum A k q → ∀ (u i : Fin n) (b : Int),
    0 < A u i → 0 < b → SupportBand A k b →
    ((k:Int)*minor A [u] [i] = (per A:Int)+b ∨
     (k:Int)*minor A [u] [i] = (per A:Int)-b) →
    (per A:Int)^5 < 10^50*(k:Int)^2*b^5 →
    ∃ rows : List (Fin n), rows.Nodup ∧ 0 < rows.length ∧ q*rows.length ≤ k ∧
      ImprovesMean A k rows

theorem compression_of_extreme (h : ExtremeDescent) : SupportCompression := by
  intro q hq
  obtain ⟨K,pK,drop⟩ := h q hq
  refine ⟨max (10^120) (max K (q*3)),by omega,?_⟩
  intro k n hk hn A hm
  have large : 10^120 ≤ (k:Int) := by omega
  have pk : 0 < (k:Int) := by omega
  have hp : 0 < (per A:Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  obtain ⟨u,i,b,hi,nb,supp,ext⟩ := support_extreme hm.1 (by omega) (by omega)
  have hle := hm.overlap_lower (by omega) (by omega) u u
  rw [show overlapNum A u u = per A from (laplace_row A u).symm] at hle
  obtain ⟨t,ht,fl,cap⟩ := floor_scale k (per A) pk hp (Int.ofNat_le.mpr hle)
  by_cases bt : b ≤ t
  · have f := floor_fifth (per A) k t hp pk ht large cap
    have s := fifth_small (per A) k t hp pk ht fl large f
    exact ⟨t,ht,s.1,fl,fun v j hj => by have := supp v j hj; omega,s.2,f⟩
  · have hb : 0 < b := by omega
    have fl' := Int.le_trans fl (Int.mul_le_mul_of_nonneg_left
      (Int.mul_self_le_mul_self (Int.le_of_lt ht) (show t ≤ b by omega)) (Int.le_of_lt pk))
    by_cases f : 10^50*(k:Int)^2*b^5 ≤ (per A:Int)^5
    · have s := fifth_small (per A) k b hp pk hb fl' large f
      exact ⟨b,hb,s.1,fl',supp,s.2,f⟩
    obtain ⟨rows,nd,pos,size,dec⟩ := drop k n (by omega) hn A hm u i b hi hb supp ext
      (Int.lt_of_not_ge f)
    exact False.elim (hm.no_mean_drop (by omega) nd pos size dec)

theorem of_extreme_descent (h : ExtremeDescent) : SparseDescent ∧ LargeDegree :=
  of_compression (compression_of_extreme h)
end Minc
