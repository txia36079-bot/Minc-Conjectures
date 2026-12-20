import PointBound
import GapScale

namespace Minc
open Kernel
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

/-- Pointwise row estimate with the mean and its common denominator eliminated. -/
theorem row_point (hus : u ≠ s) (i : Fin n) (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (nn : 0 ≤ m) (width : 5000000000*m ≤ (per A : Int))
    (cap : (k:Int)*minor A [u] [i] ≤ 2*(overlapNum A u s:Int))
    (gap : A u i + A s i < k) (floor : (per A : Int)*per A ≤ (k:Int)*(m*m))
    (band : InBand A m u s) :
    let P := (per A : Int)
    let c := (minor A [u] [i] : Int)
    let cs := (minor A [s] [i] : Int)
    let Y := c*A u i-cs*A s i
    let y := c*A u i+cs*A s i;
    -(21*m*c*(y+3*m)) ≤ P*(tiltNum A u s i-c*Y) ∧
      P*(tiltNum A u s i-c*Y) ≤ 21*m*c*(y+3*m) := by
  intro P c cs Y y
  have small : 1000*m ≤ (per A : Int) := by omega
  obtain ⟨D,hd,b,hb,hw,mass,l,r⟩ := row_estimate hus i bands hm hk budget small gap
  have gg := gap_scale hm budget hus nn small floor band
  have left : 0 ≤ c*A u i := Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  have right : 0 ≤ cs*A s i := Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  have yy : -y ≤ Y ∧ Y ≤ y := by unfold Y y; omega
  exact point_bound i bands hm hk budget nn width cap D hd b hb
    (tiltNum A u s i) Y (gapNum A u s) (3*m) y
    (Schur.M (background A u s) (row A s) (meanNumerator A u s i b) (row A u))
    (gap_nonneg A u s hus) (by omega) gg (Int.add_nonneg left right) yy hw mass l r

end Minc
