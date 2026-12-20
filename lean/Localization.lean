import Microscopic
import Witness

namespace Minc

/-- Support compression together with a zero in a sufficiently narrow overlap interval. -/
def Localization : Prop :=
  ∀ q : Nat, 0 < q → ∃ K : Nat, 0 < K ∧ ∀ k n : Nat, K ≤ k → k ≤ n →
    ∀ A : Matrix n, LocalMinimum A k q → ∀ u i, 2 ≤ A u i →
      ∃ (e r : Int) (s : Fin n), 0 < e ∧ 5000000000000*e ≤ (per A : Int) ∧
        (per A:Int)*per A ≤ (k:Int)*(e*e) ∧ SupportBand A k e ∧
        10^50*(k:Int)*e^3 ≤ (per A:Int)^3 ∧ 10^50*(k:Int)^2*e^5 ≤ (per A:Int)^5 ∧
        r ≤ e ∧ InBand A r u s ∧ 10^20*(k:Int)*r*e ≤ (per A:Int)^2 ∧ A s i = 0

theorem cases_of_localization (h : Localization) : AnalyticCases := by
  intro q hq
  obtain ⟨K,pK,localize⟩ := h q hq
  refine ⟨max K (q*3),by omega,?_⟩
  intro k n hk hn A hm u i hi
  obtain ⟨e,r,s,he,width,floor,supp,cube,fifth,le,band,small,hs⟩ :=
    localize k n (by omega) hn A hm u i hi
  exact False.elim (microscopic hm (by omega) hn (by omega) he width floor supp
    cube fifth le band small hi hs)

theorem of_localization (h : Localization) : SparseDescent ∧ LargeDegree :=
  of_cases (cases_of_localization h)
end Minc
