import EnergyBudget
import TestImageScale
import TestTriangle
import ColumnCost

namespace Minc.Raw
variable {n k q : Nat} {A : Matrix n} {u s i a : Fin n} {e r : Int}

theorem test_cost (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (ci : ColumnClose A e u s i) (ca : ColumnClose A e u s a) :
    cost A u s (test i a) (test i a) ≤ testBudget k e := by
  have l := column_cost hus hm hk budget nn width floor supp ci
  have r := column_cost hus hm hk budget nn width floor supp ca
  have h := test_triangle A u s hm hk budget hus i a
  have g := image_scaled hm hk hn budget nn (by omega) floor supp i a
  unfold cost testBudget
  simp only [Int.mul_assoc] at l r g ⊢
  omega

theorem rigidity (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (le : r ≤ e) (band : InBand A r u s)
    (hi : 2 ≤ A u i) (hs : A s i = 0)
    (small : 100000*(k:Int)*r*e ≤ (per A:Int)^2)
    (E F H : Int) (he : 0 ≤ E) (hf : 0 ≤ F) (hh : 0 ≤ H)
    (size : 16*E ≤ (per A:Int)^2) (cap : 16*(k:Int)*H ≤ (k:Int)^2*(per A:Int)^2)
    (product : 128*globalBudget (per A) k e r E F*testBudget k e ≤ ((k:Int)^2*(per A:Int)^2)^2)
    (hz : Controlled A u s k (rowDiff A u s) E)
    (hb : Controlled A u s k (gram A (rowDiff A u s)) F)
    (hv : ∀ a, A u a < A s a → Controlled A u s k (gram A (test i a)) H) : False := by
  obtain ⟨a,ha⟩ := deficit_witness hm.1 (show A s i < A u i by omega)
  have near := near_of_band hus hm hk budget nn width floor
    (by unfold InBand at band ⊢; omega)
  exact budget_conflict hus hm hk hn budget nn width floor supp le band hi hs ha small
    E F H he hf hh size cap product hz hb (hv a ha)
    (test_cost hus hm hk hn budget nn width floor supp (near i (.inl (by omega)))
      (near a (.inr (by omega))))
end Minc.Raw
