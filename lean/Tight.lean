import HallBound

namespace Minc

/-- A square block containing the full support of its rows already saturates
all its columns. Count the mass of this block with one extra row. -/
theorem tight {n k : Nat} (A : Matrix n) (ha : Regular A k)
    (R C : List (Fin n)) (hr : R.Nodup) (_hc : C.Nodup)
    (hlen : R.length = C.length) (h : ∀ r ∈ R, ∀ c, c ∉ C → A r c = 0)
    (s j : Fin n) (hs : s ∉ R) (hj : j ∈ C) : A s j = 0 := by
  have lower : R.length * k ≤ (R.map fun r => (C.map (A r)).sum).sum := by
    apply Hall.lower
    intro r hR
    rw [← ha.1 r]
    apply Hall.cover (A r) _ _ (Column.range_nodup _)
    intro c _ hp
    exact Classical.byContradiction fun hn => Nat.ne_of_gt hp (h r hR c hn)
  have upper : ((s :: R).map fun r => (C.map (A r)).sum).sum ≤ C.length * k := by
    rw [Column.exchange (s :: R) C A]
    apply Hall.upper
    intro c _
    rw [← ha.2 c]
    exact Hall.cover _ _ _ (List.nodup_cons.mpr ⟨hs, hr⟩) (fun r _ _ => Column.range_mem r)
  rw [List.map_cons, List.sum_cons, Column.take_out C j hj (A s), ← hlen] at upper
  omega

end Minc
