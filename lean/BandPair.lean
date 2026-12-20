import BandKernel
import PairPolar
import ScaleBand

namespace Minc.BandTriple
open Kernel Cubic
variable {n k q : Nat} {A : Matrix n} {u s t v : Fin n} {m : Int}

theorem pair (ht : BandTriple A k m u s t) (hv : BandTriple A k m u s v)
    (hvt : v ≠ t) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (width : 1000*m ≤ (per A : Int)) (i : Fin n) (z : Fin n → Int) (R S : Int)
    (hr : 0 ≤ R) (scale : 220*m*R ≤ (per A : Int))
    (hz : ((List.finRange n).map fun j => z j * second A u s j i).sum = 0)
    (hs : S*S*schur A u s t i z z ≤
      gNum A u s t i * gNum A u s t i * (gNum A u s v i * gNum A u s v i)) :
    let Gt := gNum A u s t i
    let Gv := gNum A u s v i
    bounded (4000*(Gt*Gt)*(Gv*Gv))
      (6*(R*R*S*(Gt*schur A u s t i (row A v) z + Gv*schur A u s v i (row A t) z))) := by
  have nn := ht.nonneg
  have err := ht.kernel_error hv hvt hm hk budget (by omega) i
  have h := scale_band _ _ _ _ (Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))) nn
    (Int.le_of_lt (hv.g_pos hm hk budget i))
    (schur_nonneg A u s t i ht.us ht.ut.symm ht.st.symm _) err width
  exact pair_polar A u s t v i ht.us ht.ut.symm ht.st.symm hv.ut.symm hv.st.symm hvt z R S
    (ht.g_pos hm hk budget i) (hv.g_pos hm hk budget i) h.1
    (by rw [four_double A u s t v i ht.ut.symm ht.st.symm hv.ut.symm hv.st.symm hvt]; exact hz)
    hs (h.2 R hr scale)
end Minc.BandTriple
