import BallControl
import ReverseShift
import GroupRows

namespace Minc
variable {n k q d : Nat} {A : Matrix n} {u s : Fin n} {r : Int}

/-- Two separated centers generate disjoint groups. The first change of
center controls the overlap against u, the second against every row of X. -/
theorem large_groups (hm : LocalMinimum A k q) (hk : 8 ≤ k) (_hn : k ≤ n)
    (budget : q*3 ≤ k) (hd : 2*d*d ≤ k)
    (ℓ : Nat) (pos : 0 < ℓ) (len : ℓ ≤ n) (h : Int)
    (large : 8*ℓ ≤ d) (wide : 100*(ℓ:Int)*per A ≤ (d:Int)*h)
    (hr : 0 < r) (width : 310000*r ≤ (per A:Int)) (kr : (per A:Int) ≤ (k:Int)*r)
    (hh : 0 < h) (tiny : 10*h ≤ r)
    (sep : (r ≤ -level A u s ∧ -level A u s ≤ 2*r) ∨
           (r ≤ level A u s ∧ level A u s ≤ 2*r)) :
    ∃ X V : List (Fin n), u ∈ X ∧ s ∈ V ∧ GroupRows A X V ℓ h (310*r) := by
  obtain ⟨X,nx,lx,ux,cx,dx⟩ := ball_control hm (by omega) (by omega) hd u ℓ pos len h large wide
  obtain ⟨V,nv,lv,sv,cv,dv⟩ := ball_control hm (by omega) (by omega) hd s ℓ pos len h large wide
  have sep' : r ≤ -level A u s ∨ r ≤ level A u s := by omega
  unfold level at sep
  have center : InBand A (2*r) s u := by unfold InBand; omega
  have first (w) (hw : w ∈ V) : InBand A (30*r) u w :=
    (reverse_shift hm (by omega) budget hr (by omega) kr center sep'
      (Int.le_of_lt hh) tiny (dv w hw u (by omega))).2.2
  refine ⟨X,V,ux,sv,?_,lx,lv,cx,cv,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨nx,nv,?_⟩
    intro v hv w hw eq
    subst v
    have close := cx w hv u ux
    have far := dv w hw u (by omega)
    unfold InBand at close
    omega
  · intro v hv w hw
    have bound := first w hw
    have mass : (overlapNum A u w:Int) ≤ 2*per A := by unfold InBand at bound; omega
    have pair := reverse_shift_wide hm (by omega) budget hr (by omega) kr bound
      (Int.le_of_lt hh) tiny (dx v hv w mass)
    refine ⟨?_,pair.2⟩
    unfold InBand at pair ⊢
    omega

end Minc
