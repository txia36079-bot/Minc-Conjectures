import PackedRadius
import LevelEdge
import Horizontal
import ManyZero

namespace Minc
variable {n k q m : Nat} {A : Matrix n} {e : Int} {u i : Fin n}

theorem many_levels (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (cap : ∀ t j, A t j ≤ m) (L : Nat) (hl : 0 < L)
    (lower : 10^17*e*e ≤ (per A:Int)*L) (le : 12*(L:Int)*m ≤ e)
    (hi : 2 ≤ A u i) :
    ∃ s, InBand A (12*(L:Int)*m) s u ∧ A s i = 0 := by
  let f := fun v => (overlapNum A v u:Int)-per A
  have pm : 0 < m := by have := cap u i; omega
  have zero : ∃ v ∈ List.finRange n, f v = 0 := by
    refine ⟨u,Laplace.member u,?_⟩
    unfold f
    rw [show overlapNum A u u = per A from (laplace_row A u).symm,Int.sub_self]
  have large := packed_radius (List.finRange n) f L m k (Int.ofNat_pos.mpr hl)
    pm (by omega) (by simpa using hn) zero
  have count : k ≤ ((List.finRange n).filter fun v =>
      decide (-(12*(L:Int)*m) ≤ f v ∧ f v ≤ 12*(L:Int)*m)).length := by
    apply large
    intro t lo high a b
    apply horizontal hm hk budget cap f L hl t a b
    intro v w j ne hv hw pv pw
    unfold f at *
    have p := (level_edge ne hm hk hn budget nn width floor supp pv pw
      (z := u) (by omega) (by omega)).1
    rw [show (overlapNum A v u:Int)-per A-((overlapNum A w u:Int)-per A) =
        (overlapNum A v u:Int)-overlapNum A w u by omega]
    exact Int.le_trans (Int.neg_le_neg lower) p
  obtain ⟨s,h,hs⟩ := many_zero hm.1 hi _ count
  exact ⟨s,by unfold InBand; exact of_decide_eq_true h,hs⟩
end Minc
