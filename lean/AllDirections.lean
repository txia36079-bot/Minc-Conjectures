import RowStep

namespace Minc.Kernel
variable {n k q : Nat} {A : Matrix n} {u s v w t : Fin n} {r e : Int}
  {S : Fin n → Prop}

/-- Uniform estimates on the original row differences in every
two-row background. The constants are independent of the group size. -/
theorem all_directions (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (reg : RowRegion A k r S) (hu : S u) (hs : S s) (hv : S v) (hw : S w) (ht : S t)
    (hus : u ≠ s) (hvw : v ≠ w) (us : InBand A e u s) (su : InBand A e s u)
    (he : 0 ≤ e) (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) :
    let d := Schur.diff 1 1 (row A u) (row A s)
    (per A:Int)*(-H A v w d d) ≤ 10^15*e*e ∧
      -(10^16)*e ≤ H A v w (row A t) d ∧ H A v w (row A t) d ≤ 10^16*e := by
  intro d
  have base : DirectionBound A d e 1 2 u s := by
    obtain ⟨a,_,b⟩ := row_base hm hk (by omega) hus us su he floor
    exact ⟨b,Or.inl (by simpa only [Int.one_mul] using a)⟩
  have last := pair_path S (DirectionBound A d e 1 2)
    (DirectionBound A d e 30 (nextCost 1 2))
    (DirectionBound A d e 868140 (nextCost 30 (nextCost 1 2)))
    (fun _ _ h => h.flip) (fun _ _ h => h.flip)
    (fun _ _ _ a b c ab cb h => h.step hm hk budget reg a b c ab cb he (by decide) (by decide))
    (fun _ _ _ a b c ab cb h => h.step hm hk budget reg a b c ab cb he (by decide) (by decide))
    hu hs hv hw hus hvw base
  have z := (last.test hm hk budget reg hv hw ht hvw he (by decide) (by decide)).2.2
  have high := Int.mul_le_mul_of_nonneg_right
    (show 10*(868140+nextCost 30 (nextCost 1 2)) ≤ 10^16 by decide) he
  rw [Int.neg_mul] at z
  rw [Int.neg_mul]
  exact ⟨Int.le_trans last.1 (Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right (by decide) he) he),by omega⟩

end Minc.Kernel
