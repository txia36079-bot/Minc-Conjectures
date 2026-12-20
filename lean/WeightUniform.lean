import WeightTotal
import WeightCompare

namespace Minc
open Average Kernel
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

/-- Uniform comparison of a squared column weight with the common scale U.
Only rows meeting the column need the triple estimates. -/
theorem weight_uniform (i : Fin n)
    (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (nn : 0 ≤ m) (width : 100000*m ≤ (per A : Int))
    (D : Int) (hd : 0 < D) (b : Fin n → Int)
    (hb : ∀ t ∈ rest u s, 0 < b t ∧ (0 < A t i → b t*gNum A u s t i = D))
    (cap : (per A : Int)*((A u i : Int)+A s i) ≤ (k:Int)*m)
    (band : InBand A m u s)
    (cell : -m ≤ (k:Int)*minor A [u] [i]-per A ∧ (k:Int)*minor A [u] [i]-per A ≤ m)
    (U : Int) (hu : 0 < U)
    (hw : 0 < total (rest u s) (fun t => (A t i:Int)*b t))
    (mass : let W := total (rest u s) (fun t => (A t i:Int)*b t)
            let d := (overlapNum A u s : Int)
            let c := (minor A [u] [i] : Int);
            -(20*m*(U*c)) ≤ (per A:Int)*(d*D*W-U*c) ∧
              (per A:Int)*(d*D*W-U*c) ≤ 20*m*(U*c))
    (t : Fin n) (ht : t ∈ rest u s) (pos : 0 < A t i) :
    let c := (minor A [u] [i] : Int);
    -(10000*m*U) ≤ (per A:Int)*((k:Int)*k*c*b t*b t-U) ∧
      (per A:Int)*((k:Int)*k*c*b t*b t-U) ≤ 10000*m*U := by
  have small : 1000*m ≤ (per A : Int) := by omega
  have sum := weight_total i bands hm hk budget nn small D hd b hb cap
  have one := (bands t ht pos).weight_close hm hk budget small i D (b t)
    ⟨(hb t ht).1,(hb t ht).2 pos⟩
  have hp := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have hc := Int.ofNat_pos.mpr (hm.minor_pos (by omega) hk u i)
  have pd : 0 < (overlapNum A u s:Int) := Int.ofNat_pos.mpr
    (Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower (by omega) hk u s))
  exact weight_compare (per A) k _ _ U _ D (b t) m hp (Int.ofNat_pos.mpr (by omega)) hc pd
    hu hw hd (hb t ht).1 nn width sum one (by rw [Int.mul_assoc (20*m) U]; exact mass)
    cell band

end Minc
