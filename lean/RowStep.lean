import RowTest
import RowEnergyTransfer
import RowTransfer
import RowBase
import PairPath

namespace Minc.Kernel
variable {n k q : Nat} {A : Matrix n} {u s t : Fin n} {r e L C : Int}
  {S : Fin n → Prop} {d : Fin n → Int}

def DirectionBound (A : Matrix n) (d : Fin n → Int) (e L C : Int) (u s : Fin n) : Prop :=
  (per A:Int)*(-H A u s d d) ≤ C*e*e ∧
    ((-(L*e) ≤ H A u s (row A u) d ∧ H A u s (row A u) d ≤ L*e) ∨
     (-(L*e) ≤ H A u s (row A s) d ∧ H A u s (row A s) d ≤ L*e))

theorem flip_H (A : Matrix n) (u s : Fin n) : H A u s = H A s u := by
  unfold H
  unfold rest
  rw [← double_erase u s,← double_erase s u,List.erase_comm u s]

theorem DirectionBound.flip (h : DirectionBound A d e L C u s) :
    DirectionBound A d e L C s u := by
  unfold DirectionBound at *
  rw [flip_H A s u]
  exact ⟨h.1,Or.symm h.2⟩

structure RowRegion (A : Matrix n) (k : Nat) (r : Int) (S : Fin n → Prop) : Prop where
  nn : 0 ≤ r
  width : 1000*r ≤ (per A:Int)
  floor : (per A:Int)*per A ≤ (k:Int)*(r*r)
  band : ∀ a b, S a → S b → InBand A r a b

theorem DirectionBound.test (h : DirectionBound A d e L C u s)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (reg : RowRegion A k r S) (hu : S u) (hs : S s) (ht : S t)
    (hus : u ≠ s) (he : 0 ≤ e) (hl : 1 ≤ L) (hc : 1 ≤ C) :
    (per A:Int) ≤ 2*H A u s (row A t) (row A t) ∧
    H A u s (row A t) (row A t) ≤ 2*(per A:Int) ∧
    -(10*(L+C))*e ≤ H A u s (row A t) d ∧ H A u s (row A t) d ≤ 10*(L+C)*e := by
  have b := reg.band
  rcases h.2 with x|x
  · exact row_test hm hk budget hus reg.nn reg.width reg.floor (b _ _ hu hs) (b _ _ hu ht)
      (b _ _ hs hu) (b _ _ hs ht) (b _ _ ht hu) (b _ _ ht hs) d e L C he hl hc x h.1
  · rw [flip_H A u s] at x ⊢
    exact row_test hm hk budget hus.symm reg.nn reg.width reg.floor (b _ _ hs hu) (b _ _ hs ht)
      (b _ _ hu hs) (b _ _ hu ht) (b _ _ ht hs) (b _ _ ht hu) d e L C he hl hc x h.flip.1

def nextCost (L C : Int) := 96*((10*(L+C))*(10*(L+C))+2*C)

theorem DirectionBound.step (h : DirectionBound A d e L C u s)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (reg : RowRegion A k r S) (hu : S u) (hs : S s) (ht : S t)
    (hus : u ≠ s) (hts : t ≠ s) (he : 0 ≤ e) (hl : 1 ≤ L) (hc : 1 ≤ C) :
    DirectionBound A d e (10*(L+C)) (nextCost L C) t s := by
  have hp := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  obtain ⟨ha,ua,hx⟩ := h.test hm hk budget reg hu hs ht hus he hl hc
  constructor
  · by_cases eq : t = u
    · subst t
      have nn := Int.mul_nonneg (show 0 ≤ 10*(L+C) by omega) (show 0 ≤ 10*(L+C) by omega)
      have cost : C ≤ nextCost L C := by unfold nextCost; omega
      exact Int.le_trans h.1 (Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_right cost he) he)
    have hg : (per A:Int) ≤ 2*H A t s (row A t) (row A t) ∧
        H A t s (row A t) (row A t) ≤ 2*(per A:Int) := by
      rw [row_overlap A t s t hts]
      have b := reg.band s t hs ht
      unfold InBand at b
      have := reg.width
      omega
    have tr := row_transfer A u s t hus eq hts (by omega) (by omega) d
    apply row_energy_transfer _ _ _ _ _ _ _ (H A t s (row A t) d) _ _ hp (by omega)
      ha ua hg.1 hg.2 hx h.1
    simpa only [Schur.M,background_eval,Int.mul_neg,Int.sub_eq_add_neg] using tr
  · left
    rw [← row_linear A u s t hus hts d]
    have y := (h.test hm hk budget reg hu hs hu hus he hl hc).2.2
    rwa [Int.neg_mul] at y
end Minc.Kernel
