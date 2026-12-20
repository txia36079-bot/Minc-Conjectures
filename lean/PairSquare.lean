import OptimizeBand
import RationalPolar
import BandKernel
import PairPolar
import ScaleBand

namespace Minc.BandTriple
open Kernel Cubic
variable {n k q : Nat} {A : Matrix n} {u s t v : Fin n} {m : Int}

theorem pair_square (ht : BandTriple A k m u s t) (hv : BandTriple A k m u s v)
    (hvt : v ≠ t) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (width : 1000*m ≤ (per A : Int)) (i : Fin n) (z : Fin n → Int)
    (hz : ((List.finRange n).map fun j => z j * second A u s j i).sum = 0) :
    let Gt := gNum A u s t i
    let Gv := gNum A u s v i
    let X := Gt*schur A u s t i (row A v) z + Gv*schur A u s v i (row A t) z
    let P := (per A : Int)
    let C := 440*440*8000*m*m
    (P*P*X)*(P*P*X) ≤ C*C*(Gt*Gt*(Gv*Gv))*schur A u s t i z z := by
  intro Gt Gv X P C
  have hp : 0 < P := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have nn := ht.nonneg
  have pm : 0 < m := by
    have e := ht.floor
    have pp : 0 < (per A:Int)*per A := Int.mul_pos hp hp
    by_cases h : m = 0
    · rw [h,Int.mul_zero,Int.mul_zero] at e
      omega
    omega
  have pt : 0 < Gt := ht.g_pos hm hk budget i
  have pv : 0 < Gv := hv.g_pos hm hk budget i
  apply optimize_band P m _ _ X hp pm width
    (Int.mul_pos (Int.mul_pos pt pt) (Int.mul_pos pv pv))
    (schur_nonneg A u s t i ht.us ht.ut.symm ht.st.symm _)
  intro R D S hr scale hd hs
  have err := ht.kernel_error hv hvt hm hk budget (by omega) i
  have h := scale_band _ _ _ _ (Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))) nn
    (Int.le_of_lt (hv.g_pos hm hk budget i))
    (schur_nonneg A u s t i ht.us ht.ut.symm ht.st.symm _) err width
  have e := pair_polar_scaled A u s t v i ht.us ht.ut.symm ht.st.symm hv.ut.symm hv.st.symm hvt z R S D
    (ht.g_pos hm hk budget i) (hv.g_pos hm hk budget i) hd h.1
    (by rw [four_double A u s t v i ht.ut.symm ht.st.symm hv.ut.symm hv.st.symm hvt]; exact hz)
    hs (h.2 R hr scale)
  simpa only [bounded,Int.mul_assoc] using e
end Minc.BandTriple
