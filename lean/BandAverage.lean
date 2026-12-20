import PairCommon
import CommonWeight
import AverageSquare

namespace Minc
open Average Kernel
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

private theorem support_total {ι : Type} (xs : List ι) (p : ι → Bool) (f : ι → Int)
    (h : ∀ t, p t = false → f t = 0) :
    total (xs.filter p) f = total xs f := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    cases e : p t
    · simpa [total,e,h t e] using ih
    · simp [total,e] at *
      exact ih

private theorem support_average {ι : Type} (xs : List ι) (p : ι → Bool)
    (w : ι → Int) (F : ι → ι → Int) (h : ∀ t, p t = false → w t = 0) :
    average (xs.filter p) w F = average xs w F := by
  have inner (t : ι) :
      total (xs.filter p) (fun v => w t * w v * F t v) =
      total xs (fun v => w t * w v * F t v) :=
    support_total xs p _ (fun v hv => by simp [h v hv])
  simp only [average,inner]
  apply support_total
  intro t ht
  simp only [h t ht, Int.zero_mul]
  clear inner
  induction xs with
  | nil => rfl
  | cons j xs ih => simpa [total] using ih

/-- Integer-weighted version of the second-order cancellation estimate. -/
theorem band_average (i : Fin n) (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (width : 1000*m ≤ (per A : Int)) :
    ∃ D : Int, 0 < D ∧ ∃ b : Fin n → Int,
      (∀ t ∈ rest u s, 0 < b t ∧ (0 < A t i → b t*gNum A u s t i = D)) ∧
      ∀ z : Fin n → Int, ((List.finRange n).map fun j => z j * second A u s j i).sum = 0 →
        let P := (per A : Int)
        let C := 440*440*8000*m*m
        let w := fun t => (A t i : Int)*b t
        let F := fun t v => P*P*b v*schur A u s t i (row A v) z
        let W := total (rest u s) w
        let Z := average (rest u s) w F
        (2*Z)*(2*Z) ≤ W*W*(total (rest u s)
          (fun t => w t*(C*C*(D*D)*schur A u s t i z z))*W) := by
  let g := fun t => if 0 < A t i then gNum A u s t i else 1
  have gp (t : Fin n) (ht : t ∈ rest u s) : 0 < g t := by
    unfold g
    split
    · next h => exact (bands t ht h).g_pos hm hk budget i
    · decide
  obtain ⟨D,hD,b,hb⟩ := common_weight (rest u s) g gp
  have val (t : Fin n) (ht : t ∈ rest u s) (pos : 0 < A t i) :
      b t*gNum A u s t i = D := by simpa [g,pos] using (hb t ht).2
  refine ⟨D,hD,b,fun t ht => ⟨(hb t ht).1, val t ht⟩,?_⟩
  intro z hz P C w F W Z
  let p := fun t => decide (0 < A t i)
  have zero (t : Fin n) (ht : p t = false) : w t = 0 := by
    simp [p] at ht
    simp [w,ht]
  have pos (t : Fin n) (ht : t ∈ (rest u s).filter p) :
      t ∈ rest u s ∧ 0 < A t i := by simpa [p] using ht
  let B := fun t => C*C*(D*D)*schur A u s t i z z
  have h := average_square ((rest u s).filter p) w F B
    (fun t ht => Int.mul_nonneg (Int.ofNat_nonneg _) (Int.le_of_lt (hb t (pos t ht).1).1))
    (fun t ht v hv => (bands t (pos t ht).1 (pos t ht).2).pair_common
      (bands v (pos v hv).1 (pos v hv).2) hm hk budget width i z hz D b
      (val t (pos t ht).1 (pos t ht).2) (val v (pos v hv).1 (pos v hv).2))
  rw [support_average _ _ _ _ zero, support_total _ _ _ zero,
    support_total _ p (fun t => w t*B t) (fun t ht => by simp [zero t ht])] at h
  exact h
end Minc
