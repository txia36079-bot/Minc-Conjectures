import RawEnergy
import MeanSchur
import RawPSD

namespace Minc.Raw
open Kernel
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

/-- Control the Schur form of a full Gram column. The two excluded
rows are handled separately: the reference row is in the kernel and
the remaining distinguished row is controlled by its curvature gap. -/
theorem gram_column (i : Fin n)
    (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (hus : u ≠ s) (gap : gapNum A u s ≤ 400*m*m) :
    (per A:Int)^2 * M A u s (col A i) (col A i) ≤
      400*m*m*(H A u s (row A s) (col A i) * H A u s (row A s) (col A i)) := by
  let xs := List.finRange n
  let w := fun t => row A t i
  let B := background A u s
  let a := row A s
  let Q := (per A : Int)*per A
  let C := 400*(m*m)
  let U := fun t => B.K a (row A t)
  let x := col A i
  have hw (t : Fin n) : 0 ≤ w t := Int.ofNat_nonneg _
  have hq : 0 ≤ Q := Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  have hc : 0 ≤ C := by
    apply Int.mul_nonneg (by decide)
    by_cases p : 0 ≤ m
    · exact Int.mul_nonneg p p
    exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
  have diag (t : Fin n) (pt : 0 < w t) :
      0 ≤ U t ∧ Q * Schur.M B a (row A t) (row A t) ≤ C * (U t * U t) := by
    have val : U t = H A u s (row A s) (row A t) := rfl
    rw [val]
    by_cases tu : t = u
    · subst t
      rw [background_su A u s hus, schur_gap A u s hus]
      refine ⟨Int.ofNat_nonneg _, ?_⟩
      rw [Int.mul_comm C]
      exact Int.mul_le_mul_of_nonneg_left (by unfold C; rw [← Int.mul_assoc]; exact gap) hq
    by_cases ts : t = s
    · subst t
      rw [background_ss A u s hus, Schur.kernel]
      rw [Int.mul_zero]
      exact ⟨Int.ofNat_nonneg _, Int.mul_nonneg hc
        (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _))⟩
    have h := bands t (rest_mem tu ts) (Int.ofNat_pos.mp pt)
    exact ⟨by rw [h.overlap_H]; exact Int.ofNat_nonneg _, h.background_error hm hk budget⟩
  have pair (t : Fin n) (pt : 0 < w t) (v : Fin n) (pv : 0 < w v) :
      Q * Schur.M B a (row A t) (row A v) ≤ C * (U t * U v) := by
    obtain ⟨ht,et⟩ := diag t pt
    obtain ⟨hv,ev⟩ := diag v pv
    exact cross_upper Q C _ _ _ _ _ hq hc ht hv (M_psd A u s hm hk budget hus _)
      et ev (M_cauchy A u s hm hk budget hus _ _)
  have eq : B.K a x = Average.total xs (fun t => w t * U t) :=
    Schur.K_sum_right B xs w (row A) a
  have inner (t : Fin n) (_ht : t ∈ xs) (pt : 0 < w t) :
      Q * Schur.M B a (row A t) x ≤ C * B.K a x * U t := by
    rw [eq,Int.mul_right_comm C,show Schur.M B a (row A t) x = _ from
      Schur.M_sum_right B a xs w (row A) (row A t)]
    apply weighted_le _ _ _ _ _ _ hw
    intro v _ pv
    rw [Int.mul_assoc C]
    exact pair t pt v pv
  have outer := weighted_le xs w (fun t => Schur.M B a (row A t) x) U Q
    (C * B.K a x) hw inner
  rw [← eq, Int.mul_assoc C] at outer
  rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_assoc 400 m m]
  change Q * Schur.M B a x x ≤ C * (B.K a x * B.K a x)
  rw [show Schur.M B a x x = _ from Schur.M_sum B a xs w (row A) x]
  exact outer

end Minc.Raw
