import LargeEndpoint
import LargeMargin
import GapTest

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u i : Fin n} {b r C : Int}

/-- A row at a controlled level and with a quadratic curvature gap,
without any upper bound on the support deviation b. -/
theorem large_gap (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 8 ≤ k) (hi : 0 < A u i) (hb : 0 < b)
    (scale : 16*(per A:Int) ≤ (k:Int)*b)
    (cell : (k:Int)*minor A [u] [i] = (per A:Int)+b ∨
            (k:Int)*minor A [u] [i] = (per A:Int)-b)
    (hr : 0 < r) (big : 100*r ≤ b) (width : 100*r ≤ (per A:Int))
    (floor : 10^6*(per A:Int)^2 ≤ (k:Int)*r^2)
    (hC : 0 < C) (cap : (per A:Int) ≤ C*r) :
    ∃ s, ((r ≤ -level A u s ∧ -level A u s ≤ 2*r) ∨
          (r ≤ level A u s ∧ level A u s ≤ 2*r)) ∧
      r*r ≤ (1000*C)*(1000*C)*gapNum A u s := by
  obtain ⟨s,branch⟩ := large_endpoint hm hq hk hi hb scale cell hr big width floor
  refine ⟨s,by omega,?_⟩
  unfold level at branch
  have hus : u ≠ s := by
    intro eq
    subst s
    rw [show overlapNum A u u = per A from (laplace_row A u).symm] at branch
    omega
  have sum : (k:Int)*(2*(per A:Int)-overlapNum A u s-overlapNum A s u) ≤ 2*(per A:Int) := by
    have h := Int.ofNat_le.mpr (overlap_lower_sum A u s hm hq hus)
    simp only [Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int)=2 from rfl,
      Int.mul_add] at h
    rw [Int.mul_sub,Int.mul_sub,Int.mul_left_comm (k:Int) 2]
    omega
  have gap := gap_nonneg A u s hus
  have hp := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have pos (v w : Fin n) : 0 < (overlapNum A v w : Int) :=
    Int.ofNat_pos.mpr (Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower hq (by omega) v w))
  have hc := Int.ofNat_pos.mpr (hm.minor_pos hq (by omega) u i)
  let P := (per A:Int)
  let M := margin A u s i k
  let L := 1000*C
  have hL : 0 < L := Int.mul_pos (by decide) hC
  have marg : r*(P+b) ≤ L*M :=
    large_margin (per A) k b (overlapNum A s u) (overlapNum A u s) (minor A [u] [i]) r C
      hp (by omega) hb (pos s u) (pos u s) hc hr big width floor branch
      (by simpa only [gapNum,Int.pow_succ,Int.pow_zero,Int.one_mul] using gap) sum cap
  have pb : 0 < P+b := Int.add_pos hp hb
  have hM : 0 ≤ M := by
    apply Int.le_of_mul_le_mul_left _ hL
    rw [Int.mul_zero]
    exact Int.le_trans (Int.le_of_lt (Int.mul_pos hr pb)) marg
  have test := gap_test A u s i hm hq (by omega) hus hi hM (Int.le_refl _)
  have maj : (k:Int)*minor A [u] [i] ≤ P+b := by unfold P; omega
  have cap2 := Int.mul_self_le_mul_self
    (Int.mul_nonneg (Int.ofNat_nonneg k) (Int.ofNat_nonneg (minor A [u] [i]))) maj
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos pb pb)
  calc
    _ = r*(P+b)*(r*(P+b)) := by ac_rfl
    _ ≤ L*M*(L*M) := Int.mul_self_le_mul_self (Int.le_of_lt (Int.mul_pos hr pb)) marg
    _ = L*L*(M*M) := by ac_rfl
    _ ≤ L*L*(gapNum A u s*((P+b)*(P+b))) :=
      Int.mul_le_mul_of_nonneg_left
        (Int.le_trans test (Int.mul_le_mul_of_nonneg_left cap2 gap))
        (Int.le_of_lt (Int.mul_pos hL hL))
    _ = _ := by unfold L; ac_rfl

end Minc
