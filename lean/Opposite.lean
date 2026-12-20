import Balance

namespace Minc
variable {n k : Nat}

private theorem map_le (xs : List (Fin n)) (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (h x) ih

/-- A strict local excess under nonnegative weights must be compensated
by a strict deficit at another point of the support. -/
theorem opposite_weighted (w f g : Fin n → Nat)
    (he : ((List.finRange n).map fun t => w t * f t).sum =
      ((List.finRange n).map fun t => w t * g t).sum)
    (u : Fin n) (hu : 0 < w u) (h : g u < f u) :
    ∃ t, 0 < w t ∧ f t < g t := by
  apply Classical.byContradiction
  intro bad
  have weak (t : Fin n) : w t * g t ≤ w t * f t := by
    by_cases z : w t = 0
    · simp [z]
    exact Nat.mul_le_mul_left _ (Nat.le_of_not_lt fun ht => bad ⟨t, Nat.pos_of_ne_zero z, ht⟩)
  have tail := map_le ((List.finRange n).erase u) _ _ weak
  have strict := Nat.mul_lt_mul_of_pos_left h hu
  rw [Column.take_out _ u (Laplace.member u) (fun t => w t * f t),
      Column.take_out _ u (Laplace.member u) (fun t => w t * g t)] at he
  omega

variable (A : Matrix n) (ha : Regular A k) (u i : Fin n)

include ha in
theorem column_mean :
    ((List.finRange n).map fun t => A t i * (k * minor A [t] [i])).sum =
    ((List.finRange n).map fun t => A t i * per A).sum := by
  have e := congrArg (fun z => k * z) ((balanced A).2 i)
  have d := congrArg (fun z => per A * z) (ha.2 i)
  dsimp only at e d
  rw [Column.scale] at e d
  rw [Nat.mul_comm (per A) k] at d
  simpa only [weight, Nat.mul_left_comm k, Nat.mul_comm (per A)] using e.trans d.symm

include ha in
theorem opposite_below (hu : 0 < A u i) (h : per A < k * minor A [u] [i]) :
    ∃ t, 0 < A t i ∧ k * minor A [t] [i] < per A :=
  opposite_weighted (fun t => A t i) (fun t => k * minor A [t] [i]) (fun _ => per A)
    (column_mean A ha i) u hu h

include ha in
theorem opposite_above (hu : 0 < A u i) (h : k * minor A [u] [i] < per A) :
    ∃ t, 0 < A t i ∧ per A < k * minor A [t] [i] :=
  opposite_weighted (fun t => A t i) (fun _ => per A) (fun t => k * minor A [t] [i])
    (column_mean A ha i).symm u hu h

end Minc
