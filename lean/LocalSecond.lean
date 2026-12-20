import LocalUnit
import SecondScale

namespace Minc
open Kernel
variable {n k q : Nat} {A : Matrix n} {e : Int} {u s i j : Fin n}

theorem local_second (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (ci : ColumnClose A e u s i) (cj : ColumnClose A e u s j) (hji : j ≠ i) :
    (per A:Int)-100*(1000*e) ≤ (k:Int)*k*second A u s i j ∧
      (k:Int)*k*second A u s i j ≤ (per A:Int)+100*(1000*e) := by
  have pt := local_unit hus hm hk hn budget nn width floor supp ci j hji
  have band := (local_bands hus hm hk budget nn width floor supp ci).1
  unfold InBand at band
  have small : 500000000000*e ≤ (per A:Int) := by omega
  obtain ⟨t,ht,hut,_⟩ := ci
  obtain ⟨v,hv,huv,_⟩ := cj
  have a := zero_cell hm hk budget nn small floor supp hut ht
  have b := zero_cell hm hk budget nn small floor supp huv hv
  have hp : 0 < (per A:Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have hc := Int.ofNat_pos.mpr (hm.minor_pos (by omega) hk u i)
  have hb := Int.ofNat_pos.mpr (hm.minor_pos (by omega) hk u j)
  have hd : 0 < (overlapNum A u s:Int) := by omega
  have hh := (second_rough hus hm hk budget i j).1
  exact second_scale (per A) (1000*e) _ _ k _ _ hp (by omega) hc hb (by omega) hd hh
    (by omega) (by omega) a b pt
end Minc
