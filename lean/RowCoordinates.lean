import BackgroundEntries
import MeanComparison
import CoordinateMass

namespace Minc.Kernel
variable {n : Nat} (A : Matrix n) (u s i : Fin n)

theorem schur_tilt (hus : u ≠ s) :
    Schur.M (background A u s) (row A s) (unitZ i) (row A u) = tiltNum A u s i := by
  unfold Schur.M
  rw [(background A u s).symm (row A s) (unitZ i)]
  simp only [background_eval,background_is A u s i hus,background_su A u s hus,
    background_ss A u s hus,background_iu A u s i hus,tiltNum,Int.mul_comm]

theorem schur_gap (hus : u ≠ s) :
    Schur.M (background A u s) (row A s) (row A u) (row A u) = gapNum A u s := by
  simp only [Schur.M,background_eval,background_su A u s hus,
    background_ss A u s hus,background_uu A u s hus,gapNum]

theorem background_positive {k q : Nat} (hm : LocalMinimum A k q)
    (hk : 2 ≤ k) (budget : q*3 ≤ k) (hus : u ≠ s) :
    0 < (background A u s).K (row A s) (row A s) := by
  rw [background_eval,background_ss A u s hus]
  exact Int.ofNat_pos.mpr (Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower (by omega) hk u s))

end Minc.Kernel
