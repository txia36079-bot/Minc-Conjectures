import IntervalRows
import ExtremeLevel

namespace Minc
variable {n k q m : Nat} {A : Matrix n} {u i : Fin n} {e : Int}

def BetweenLevel (A : Matrix n) (k : Nat) (u i : Fin n) (e : Int) (s : Fin n) : Prop :=
  ((k:Int)*minor A [u] [i] = (per A:Int)+e ∧
    e ≤ -16*level A u s ∧ -16*level A u s ≤ 2*e) ∨
  ((k:Int)*minor A [u] [i] = (per A:Int)-e ∧
    e ≤ 16*level A u s ∧ 16*level A u s ≤ 2*e)

/-- One interval touches the reference level, the other is placed near
a tenth of the extremal deviation, with sign fixed by that deviation. -/
theorem cluster_intervals (hm : LocalMinimum A k q) (hk : 8 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (big : 1000 ≤ e) (width : 500000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (cap : ∀ t j, A t j ≤ m) (L : Nat) (hl : 0 < L)
    (lower : 10^17*e*e ≤ (per A:Int)*L)
    (N ℓ : Nat) (size : 2*m*ℓ ≤ k*N) (short : 1000*(6*(L:Int)*N) ≤ e)
    (hi : 0 < A u i) (scale : 16*(per A:Int) ≤ (k:Int)*e)
    (cell : (k:Int)*minor A [u] [i] = (per A:Int)+e ∨
            (k:Int)*minor A [u] [i] = (per A:Int)-e) :
    let H := 6*(L:Int)*N
    ∃ U V : List (Fin n), U.Nodup ∧ V.Nodup ∧ U.length = ℓ ∧ V.length = ℓ ∧
      (∀ v ∈ U, -H ≤ level A u v ∧ level A u v ≤ H) ∧
      (∀ w ∈ V, BetweenLevel A k u i e w) ∧
      ∀ v ∈ V, ∀ w ∈ V, level A u v - level A u w ≤ H := by
  intro H
  have pos : 0 ≤ H := Int.mul_nonneg (by omega) (Int.ofNat_nonneg _)
  change 1000*H ≤ e at short
  have pm : 0 < m := Nat.lt_of_lt_of_le hi (cap u i)
  have ref : level A u u = 0 := by
    rw [level, show overlapNum A u u = per A from (laplace_row A u).symm, Int.sub_self]
  have get (x y : Fin n) (t : Int) (lo : level A u x ≤ t) (high : t+H ≤ level A u y)
      (left : -e ≤ t) (right : t+H ≤ e) :
      ∃ rows : List (Fin n), rows.Nodup ∧ rows.length = ℓ ∧
        ∀ v ∈ rows, t ≤ level A u v ∧ level A u v ≤ t+H :=
    band_interval hm (by omega) hn budget (by omega) width floor supp cap L hl lower
      u x y t N ℓ pm size lo high left right
  have ex := extreme_level hm (by omega) hk hi (by omega : 0 < e) scale cell
  dsimp only at ex
  rw [show min e (per A:Int) = e from Int.min_eq_left (by omega)] at ex
  rcases ex with ⟨eq,s,hs⟩ | ⟨eq,s,hs⟩
  · have far : 4*level A u s ≤ -e := by unfold level; omega
    obtain ⟨U,du,lu,fu⟩ := get s u (-H) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨V,dv,lv,fv⟩ := get s u (-(e/10)) (by omega) (by omega) (by omega) (by omega)
    refine ⟨U,V,du,dv,lu,lv,?_,?_,?_⟩
    · intro v hv; have := fu v hv; omega
    · intro w hw; have := fv w hw
      exact Or.inl ⟨eq,by omega,by omega⟩
    · intro v hv w hw; have a := fv v hv; have b := fv w hw; omega
  · have far : e ≤ 4*level A u s := hs
    obtain ⟨U,du,lu,fu⟩ := get u s 0 (by omega) (by omega) (by omega) (by omega)
    obtain ⟨V,dv,lv,fv⟩ := get u s (e/10) (by omega) (by omega) (by omega) (by omega)
    refine ⟨U,V,du,dv,lu,lv,?_,?_,?_⟩
    · intro v hv; have := fu v hv; omega
    · intro w hw; have := fv w hw
      exact Or.inr ⟨eq,by omega,by omega⟩
    · intro v hv w hw; have a := fv v hv; have b := fv w hw; omega

end Minc
