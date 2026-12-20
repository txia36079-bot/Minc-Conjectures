import ClusterIntervals
import ClusterSpread
import SparseCandidate
import SmallGap

namespace Minc
variable {n k q m : Nat} {A : Matrix n} {u i : Fin n} {e : Int}

structure GroupRows (A : Matrix n) (U V : List (Fin n)) (ℓ : Nat) (h r : Int) : Prop where
  distinct : (U ++ V).Nodup
  left_size : U.length = ℓ
  right_size : V.length = ℓ
  left_close : ∀ v ∈ U, ∀ w ∈ U, InBand A h v w
  right_close : ∀ v ∈ V, ∀ w ∈ V, InBand A h v w
  across : ∀ v ∈ U, ∀ w ∈ V, InBand A r v w ∧ InBand A r w v

theorem small_groups (hm : LocalMinimum A k q) (hk : 8 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (big : 1000 ≤ e) (width : 500000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (cap : ∀ t j, A t j ≤ m) (L : Nat) (hl : 0 < L)
    (lower : 10^17*e*e ≤ (per A:Int)*L)
    (N ℓ : Nat) (pn : 0 < N) (pos : 0 < ℓ) (large : 10^6*(per A:Int)^2 ≤ (ℓ:Int)*e*e) (wide : 10^8*(per A:Int)^2 ≤ (k:Int)*e^2) (size : 2*m*ℓ ≤ k*N) (short : 1000*(6*(L:Int)*N) ≤ e)
    (hi : 0 < A u i) (scale : 16*(per A:Int) ≤ (k:Int)*e)
    (cell : (k:Int)*minor A [u] [i] = (per A:Int)+e ∨
            (k:Int)*minor A [u] [i] = (per A:Int)-e) :
    let H := 6*(L:Int)*N
    ∃ X V : List (Fin n), ∃ s ∈ V, u ∈ X ∧ e*e ≤ 10^18*gapNum A u s ∧
      GroupRows A X V ℓ (2*H+L) e := by
  intro H
  obtain ⟨U,V,nd,nv,lu,lv,a,b,diam⟩ := cluster_intervals hm hk hn budget big width floor supp
    cap L hl lower N ℓ size short hi scale cell
  have le : (L:Int) ≤ H := by
    have := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ N by omega) (show 0 ≤ 6*(L:Int) by omega)
    rw [Int.mul_one] at this
    exact Int.le_trans (by omega) this
  change 1000*H ≤ e at short
  have zu : level A u u = 0 := by
    unfold level
    rw [show overlapNum A u u = per A from (laplace_row A u).symm]
    omega
  obtain ⟨X,nx,lx,ux,c⟩ := include_candidate U nd lu pos
    (fun v => -H ≤ level A u v ∧ level A u v ≤ H) u a (by omega)
  obtain ⟨s,sv,sp⟩ := sparse_candidate hm.1 V nv lv pos i
  have left (v) (hv : v ∈ X) : -e ≤ level A u v ∧ level A u v ≤ e := by
    have := c v hv
    omega
  have right (v) (hv : v ∈ V) : -e ≤ level A u v ∧ level A u v ≤ e := by
    have := b v hv
    unfold BetweenLevel at this
    omega
  have gap := small_gap hm hk hn budget (by omega) width wide supp hi (b s sv) pos sp large
  refine ⟨X,V,s,sv,ux,gap,?_,lx,lv,?_,?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨nx,nv,?_⟩
    intro v hv w hw eq
    subst w
    have := b v hw
    unfold BetweenLevel at this
    have := c v hv
    omega
  · intro v hv w hw
    apply cluster_spread hm (by omega) hn budget (by omega) width floor supp lower (left v hv) (left w hw)
    have := c v hv
    have := c w hw
    omega
  · intro v hv w hw
    apply cluster_spread hm (by omega) hn budget (by omega) width floor supp lower (right v hv) (right w hw)
    have := diam v hv w hw
    have := diam w hw v hv
    omega
  · intro v hv w hw
    have a1 := cluster_error hm (by omega) hn budget (by omega) width floor supp lower (left v hv) (right w hw)
    have a2 := cluster_error hm (by omega) hn budget (by omega) width floor supp lower (right w hw) (left v hv)
    have := b w hw
    unfold BetweenLevel at this
    have := c v hv
    change (-e ≤ level A w v ∧ level A w v ≤ e) ∧ -e ≤ level A v w ∧ level A v w ≤ e
    omega
end Minc
