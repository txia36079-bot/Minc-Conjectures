import AssembleResidual
import LeadingResidual
import CubicResidual
import CellCorrection
import CoordinateTest
import EntryMassBound
import WeightUniform
import LocalTilt
import ColumnResidual

namespace Minc.Raw
open Kernel Average
variable {n k q : Nat} {A : Matrix n} {u s i : Fin n} {e : Int}

def allowance (P k m g B l : Int) : Int :=
  10000000000*k*m*m*g+100*P*P*m*l+64*k*m*m*(B+g)+400040*k*m*m*g

set_option maxHeartbeats 1000000 in
theorem raw_point (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (close : ColumnClose A e u s i) (y : Fin n → Int) (g B l : Int)
    (hg : 0 ≤ g) (hB : 0 ≤ B) (hl : 0 ≤ l)
    (hy : M A u s y y ≤ g*g) (hH : -B ≤ H A u s (row A s) y ∧ H A u s (row A s) y ≤ B)
    (hi : -l ≤ y i ∧ y i ≤ l) :
    let E := allowance (per A) k (1000*e) g B l
    (-E ≤ (per A:Int)*residual A u s k i y ∧ (per A:Int)*residual A u s k i y ≤ E) := by
  let P := (per A:Int)
  let m := 1000*e
  let c := (minor A [u] [i]:Int)
  let d := (overlapNum A u s:Int)
  have hp : 0 < P := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have pk : 0 < (k:Int) := by omega
  have hc : 0 < c := Int.ofNat_pos.mpr (hm.minor_pos (by omega) hk u i)
  have mn : 0 ≤ m := by unfold m; omega
  have ws : 500000000000*e ≤ (per A:Int) := by omega
  have small : 1000*m ≤ P := by unfold m P; omega
  obtain ⟨band,bands⟩ := local_bands hus hm hk budget nn width floor supp close
  have bd : -m ≤ d-P ∧ d-P ≤ m := band
  have pd : 0 < d := by omega
  have cell : -m ≤ (k:Int)*c-P ∧ (k:Int)*c-P ≤ m := by
    obtain ⟨t,ht,ut,_⟩ := close
    have h := zero_cell hm hk budget nn ws floor supp ut ht
    unfold m c P
    omega
  have cap : (k:Int)*c ≤ 2*P := by omega
  have gap := support_gap hm hk hn budget nn ws floor supp u s i
  obtain ⟨D,hD,b,hb,hw,mass,est⟩ := all_coordinates hus i bands hm hk budget small gap
  let W := total (rest u s) (fun t => (A t i:Int)*b t)
  let x := meanNumerator A u s i b
  let U := H A u s (row A s) x
  let V := d*D*W
  have hv : 0 < V := Int.mul_pos (Int.mul_pos pd hD) hw
  obtain ⟨hu,scale,err⟩ := mass_ratio P d c D W U m hp pd hc hD hw mn small mass
  let T := M A u s (unitZ i) y
  let L := M A u s x y
  let Z := H A u s (unitZ i) y
  let R := d*((c*y i-Z*(A s i:Int))*(D*W))-(U*T-c*L)
  have entries := entry_mass_bound hm hk hn budget nn ws floor supp u s i
  have uniform := weight_uniform i bands hm hk budget mn (by omega)
    D hD b hb entries.1 band cell U hu hw (by simpa only [m,Int.mul_assoc] using err)
  have colerr := column_residual hm.1 hus i P m c U g b y hp hu mn hg entries.1 uniform
    (mixed_row hm hk budget hus nn width floor supp close y g hg hy)
  have coord := coordinate_test A u s hm hk budget hus i y g hg hy
  have corr := cell_correction P k d c U V (A s i) (H A u s (row A s) y) B g T Z m
    hp pk pd hc hu hv (Int.ofNat_nonneg _) hB hg mn cap (by omega) scale entries.2 hH coord.1 coord.2
  have lead := leading_residual P k c U V m (y i) l hp pk hc hu mn hl small cell
    (by unfold V; simpa only [Int.mul_assoc] using err) hi
  have Cnn : 0 ≤ 440*440*8000*m*m := Int.mul_nonneg (Int.mul_nonneg (by decide) mn) mn
  have ps := M_psd A u s hm hk budget hus y
  have rem := remainder_scalar _ W D d c U k (M A u s y y) T R P Cnn hw hD pd hc hu pk ps hp
    (weight_upper i bands hm hk budget small D hD b hb) (by omega) scale
    (by rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]; exact est y)
  have cubic := cubic_residual P k c U R m g _ hp pk hc hu mn hg ps cap hy rem
  have result := assemble_residual P k U V c T (y i) Z (A s i) L (M A u s (col A i) y)
    R m g B l hu (by unfold R V; congr 1; ac_rfl) cubic lead corr colerr
  simp only [residual,Int.pow_succ,Int.pow_zero,Int.one_mul]
  exact result
end Minc.Raw
