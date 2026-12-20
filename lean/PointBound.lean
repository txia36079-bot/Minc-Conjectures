import PointScalar
import PointRoot
import MassRatio
import RemainderScalar
import WeightUpper
import RowEstimate
import UnitEstimate

namespace Minc
open Kernel Average
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

theorem point_bound (i : Fin n) (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (nn : 0 ≤ m) (width : 5000000000*m ≤ (per A : Int))
    (cap : (k:Int)*minor A [u] [i] ≤ 2*(overlapNum A u s:Int))
    (D : Int) (hd : 0 < D) (b : Fin n → Int)
    (hb : ∀ t ∈ rest u s, 0 < b t ∧ (0 < A t i → b t*gNum A u s t i = D))
    (T Y G g y L : Int) (hg : 0 ≤ G) (gs : 0 ≤ g) (gg : G ≤ g*g)
    (ys : 0 ≤ y) (yy : -y ≤ Y ∧ Y ≤ y) :
      let W := total (rest u s) (fun t => (A t i:Int)*b t)
      let x := meanNumerator A u s i b
      let P := (per A : Int)
      let C := 440*440*8000*m*m
      let d := (overlapNum A u s : Int)
      let c := (minor A [u] [i] : Int)
      let U := H A u s (row A s) x
      let R := d*(Y*(D*W)) - (U*T-c*L)
      0 < W → ((P-20*m)*(U*c) ≤ P*(d*D*W) ∧ P*(d*D*W) ≤ (P+20*m)*(U*c)) →
      P*P*(L*L) ≤ 400*(m*m)*(U*U)*G →
      (2*(P*P*R))*(2*(P*P*R)) ≤ C*C*W*W*W*D*d*(c^2*G-T^2) →
      -(21*m*c*(y+g)) ≤ P*(T-c*Y) ∧ P*(T-c*Y) ≤ 21*m*c*(y+g) := by
  intro W x P C d c U R hw mass l r
  have hp : 0 < P := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have hc : 0 < c := Int.ofNat_pos.mpr (hm.minor_pos (by omega) hk u i)
  have pd : 0 < d := Int.ofNat_pos.mpr
    (Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower (by omega) hk u s))
  have small : 1000*m ≤ (per A : Int) := by omega
  obtain ⟨pu,scale,err⟩ := mass_ratio P d c D W U m hp pd hc hd hw nn small mass
  have ww := weight_upper i bands hm hk budget small D hd b hb
  have pc : 0 ≤ C := Int.mul_nonneg (Int.mul_nonneg (by decide) nn) nn
  have rem := remainder_scalar C W D d c U k G T R P pc hw hd pd hc pu
    (Int.ofNat_pos.mpr (by omega)) hg hp ww cap scale
    (by simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using r)
  have h := point_root P m U c G g L R hp pu hc nn hg gs gg width l rem
  exact point_scalar P m U c (d*D*W) T Y L R g y hp pu hc nn gs ys
    (by unfold R; rw [show d*(Y*(D*W)) = d*D*W*Y by ac_rfl]) err yy h.1 h.2
end Minc
