import Localization
import ManyLevels
import NarrowReverse
import Radius

namespace Minc

def SupportCompression : Prop :=
  ∀ q : Nat, 0 < q → ∃ K : Nat, 0 < K ∧ ∀ k n : Nat, K ≤ k → k ≤ n →
    ∀ A : Matrix n, LocalMinimum A k q →
      ∃ e : Int, 0 < e ∧ 500000000000000*e ≤ (per A : Int) ∧
        (per A:Int)*per A ≤ (k:Int)*(e*e) ∧ SupportBand A k e ∧
        10^50*(k:Int)*e^3 ≤ (per A:Int)^3 ∧ 10^50*(k:Int)^2*e^5 ≤ (per A:Int)^5

private theorem radius_floor (P k e L m : Int) (hp : 0 < P) (hk : 0 < k)
    (he : 0 < e) (hl : 0 < L) (hm : 0 < m)
    (floor : P*P ≤ k*(e*e)) (lower : 10^17*e*e ≤ P*L) :
    P ≤ k*(12*L*m) := by
  have b : e*e ≤ P*L := by
    apply Int.le_trans _ lower
    rw [Int.mul_assoc]
    simpa using Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ 10^17 by decide)
      (Int.le_of_lt (Int.mul_pos he he))
  have l : L ≤ 12*L*m := by
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (Int.le_of_lt hl)
    rw [Int.mul_one] at h
    rw [Int.mul_assoc]
    omega
  apply Int.le_of_mul_le_mul_left _ hp
  rw [Int.mul_left_comm P k]
  exact Int.le_trans floor (Int.mul_le_mul_of_nonneg_left
    (Int.le_trans b (Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt hp))) (Int.le_of_lt hk))

theorem localization_of_compression (h : SupportCompression) : Localization := by
  intro q hq
  obtain ⟨K,pK,compress⟩ := h q hq
  refine ⟨max K (q*3),by omega,?_⟩
  intro k n hk hn A hm u i hi
  obtain ⟨e,he,width,floor,supp,cube,fifth⟩ := compress k n (by omega) hn A hm
  have pk : 2 ≤ k := by omega
  have budget : q*3 ≤ k := by omega
  have hp : 0 < (per A:Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  obtain ⟨v,j,cap⟩ := Raw.max_entry A i
  have pm : 0 < (A v j:Int) := by have := cap u i; omega
  have mass := support_entry hm pk hn budget (Int.le_of_lt he) (by omega) floor supp v j
  have pe := per_le_square hm pk (by omega) floor
  obtain ⟨L,hl,lower,le,small⟩ := radius (per A) k e (A v j) hp (by omega) he pm pe mass cube fifth
  rw [show 120*(L:Int)*A v j = 10*(12*(L:Int)*A v j) by
    rw [show (120:Int) = 10*12 by decide]; ac_rfl] at le small
  have pos := Int.mul_pos (Int.mul_pos (show (0:Int)<12 by decide) (Int.ofNat_pos.mpr hl)) pm
  obtain ⟨s,band,hs⟩ := many_levels hm pk hn budget (Int.le_of_lt he) width floor supp cap L hl
    lower (by omega) hi
  have hus : u ≠ s := by intro eq; subst s; omega
  have kr := radius_floor _ _ _ _ _ hp (show 0 < (k:Int) by omega) he (Int.ofNat_pos.mpr hl)
    pm floor lower
  have rev := narrow_reverse hus hm pk budget (by omega) (by omega) kr band
  exact ⟨e,_,s,he,by omega,floor,supp,cube,fifth,le,rev,small,hs⟩

theorem of_compression (h : SupportCompression) : SparseDescent ∧ LargeDegree :=
  of_localization (localization_of_compression h)
end Minc
