import BandRows
import ManyLevels

namespace Minc
variable {n k q m : Nat} {A : Matrix n} {e : Int}

def level (A : Matrix n) (u v : Fin n) : Int := (overlapNum A v u:Int) - per A

/-- Obtain a prescribed number of distinct rows in any interval crossed
by the overlap levels and contained in the controlled range. -/
theorem band_interval (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (cap : ∀ t j, A t j ≤ m) (L : Nat) (hl : 0 < L)
    (lower : 10^17*e*e ≤ (per A:Int)*L)
    (u x y : Fin n) (t : Int) (N ℓ : Nat) (pm : 0 < m) (size : 2*m*ℓ ≤ k*N)
    (lo : level A u x ≤ t) (hi : t+6*(L:Int)*N ≤ level A u y)
    (left : -e ≤ t) (right : t+6*(L:Int)*N ≤ e) :
    ∃ rows : List (Fin n), rows.Nodup ∧ rows.length = ℓ ∧
      ∀ v ∈ rows, t ≤ level A u v ∧ level A u v ≤ t+6*(L:Int)*N := by
  let f := fun v => level A u v - t
  have step : 3*(2*(L:Int)) = 6*(L:Int) := by omega
  have count (j : Nat) (hj : j < N) :
      k ≤ 2*m*((List.finRange n).filter fun v =>
        decide (3*(2*(L:Int))*j ≤ f v ∧ f v ≤ 3*(2*(L:Int))*j+2*(2*(L:Int)))).length := by
    let a := 6*(L:Int)*j
    have pos : 0 ≤ a := Int.mul_nonneg (by omega) (Int.ofNat_nonneg _)
    have last : a+6*(L:Int) ≤ 6*(L:Int)*N := by
      have p := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hj) (show 0 ≤ 6*(L:Int) by omega)
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one] at p
      exact p
    have high : a+2*(L:Int) ≤ f y := by unfold f; omega
    have low : f x < a+2*(L:Int) := by unfold f; omega
    have cut := horizontal hm hk budget cap f L hl (a+2*(L:Int))
      ⟨y,Laplace.member y,high⟩ ⟨x,Laplace.member x,low⟩ (by
        intro v w c ne hv hw pv pw
        unfold f level at hv hw ⊢
        have p := (level_edge ne hm hk hn budget nn width floor supp pv pw
          (z := u) (by omega) (by omega)).1
        rw [show (overlapNum A v u:Int)-per A-t-((overlapNum A w u:Int)-per A-t) =
          (overlapNum A v u:Int)-overlapNum A w u by omega]
        exact Int.le_trans (Int.neg_le_neg lower) p)
    rw [show a+2*(L:Int)-2*L = a by omega,
        show a+2*(L:Int)+2*L = a+2*(2*(L:Int)) by omega] at cut
    rw [step]
    exact cut
  obtain ⟨rows,_,nd,len,h⟩ := band_rows (List.finRange n) (range_nd n) f
    (2*(L:Int)) (by omega) N m k ℓ size pm count
  refine ⟨rows,nd,len,?_⟩
  intro v hv
  have a := h v hv
  rw [step] at a
  unfold f at a
  omega

end Minc
