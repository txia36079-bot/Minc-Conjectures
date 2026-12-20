import BandCount
import Mixed
import Balance

namespace Minc.Cut
variable {n k q m : Nat} {A : Matrix n} {S T : List (Fin n)}

/-- Number of across-cut label pairs, counted with multiplicity. -/
def crossMass (A : Matrix n) (S T : List (Fin n)) :=
  total (List.finRange n) fun j => pairs S T (fun v => A v j)

private theorem pos_total (xs : List (Fin n)) (f : Fin n → Nat)
    (j : Fin n) (hj : j ∈ xs) (hf : 0 < f j) : 0 < total xs f := by
  unfold total
  rw [Column.take_out xs j hj]
  exact Nat.add_pos_left hf _

theorem crossMass_pos (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*2 ≤ k)
    (partition : (S ++ T).Perm (List.finRange n)) (hs : S ≠ []) (ht : T ≠ []) :
    0 < crossMass A S T := by
  obtain ⟨u,hu,s,hst,i,pu,ps⟩ := hm.mixed budget hk partition hs ht
  apply pos_total _ _ i (Laplace.member i)
  rw [pairs_eq]
  exact Nat.mul_pos (pos_total S _ u hu pu) (pos_total T _ s hst ps)

private theorem split_total (S T : List (Fin n)) (w : Fin n → Nat) :
    total (S ++ T) w = total S w + total T w := by
  induction S with
  | nil => simp [total]
  | cons a S ih =>
    simp only [total,List.cons_append,List.map_cons,List.sum_cons,Nat.add_assoc] at *
    rw [ih]

private theorem scale_total_le (xs : List (Fin n)) (f g : Fin n → Nat) (a b : Nat)
    (h : ∀ j, a*f j ≤ b*g j) : a*total xs f ≤ b*total xs g := by
  induction xs with
  | nil => simp [total]
  | cons j xs ih =>
    change a*(f j + total xs f) ≤ b*(g j + total xs g)
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (h j) ih

theorem crossMass_bound (ha : Regular A k)
    (partition : (S ++ T).Perm (List.finRange n))
    (cap : ∀ v j, A v j ≤ m) (b : Fin n → Bool) :
    k * crossMass A (S.filter b) (T.filter b) ≤
      m*((S.filter b).length + (T.filter b).length) * crossMass A S T := by
  apply scale_total_le
  intro j
  apply band_count_sharp S T (fun v => A v j) k m b _ (fun v => cap v j)
  rw [← split_total, total_perm partition]
  exact ha.2 j

end Minc.Cut
