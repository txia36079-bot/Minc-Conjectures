import SupportEntry

namespace Minc
open Kernel
variable {n k q : Nat} {A : Matrix n} {e : Int} {u s i : Fin n}

/-- A positive entry in column i links the two reference rows in both directions. -/
def ColumnClose (A : Matrix n) (e : Int) (u s i : Fin n) : Prop :=
  ∃ t, 0 < A t i ∧ InBand A (100*e) u t ∧ InBand A (100*e) t u ∧
    InBand A (100*e) s t ∧ InBand A (100*e) t s

theorem local_bands (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (close : ColumnClose A e u s i) :
    InBand A (1000*e) u s ∧
      ∀ v ∈ rest u s, 0 < A v i → BandTriple A k (1000*e) u s v := by
  obtain ⟨t,ht,hut,htu,hst,hts⟩ := close
  have wide (r : Int) (hr : e ≤ r) : (per A:Int)*per A ≤ (k:Int)*(r*r) :=
    Int.le_trans floor (Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul hr hr nn (by omega)) (Int.ofNat_nonneg _))
  have chain (x y : Fin n) (a : InBand A (100*e) x t) (b : InBand A (100*e) t y) :
      InBand A (1000*e) x y := by
    have h := chain_band hm hk budget (show 0 ≤ 10*e by omega) (by omega)
      (wide _ (by omega)) (u := x) (t := t) (v := y)
    rw [show 10*(10*e) = 100*e by omega, show 100*(10*e) = 1000*e by omega] at h
    exact h a b
  have together (x y : Fin n) (hx : 0 < A x i) (hy : 0 < A y i) :
      InBand A (100*e) x y := by
    have h := shared_band hm hk budget nn (by omega) floor supp hx hy
    unfold InBand at h ⊢
    omega
  have pair := chain u s hut hts
  refine ⟨pair, ?_⟩
  intro v hv pos
  have ne : v ≠ u ∧ v ≠ s := by simpa [rest,Laplace.member] using hv
  have hp := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have htv := together t v ht pos
  have hvt := together v t pos ht
  exact ⟨hus, ne.1.symm, ne.2.symm, by omega, wide _ (by omega),
    pair, chain u v hut htv, chain s u hst htu, chain s v hst htv,
    chain v u hvt htu, chain v s hvt hts⟩

end Minc
