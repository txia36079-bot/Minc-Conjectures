import Balance

namespace Minc
namespace CutSign
open Cut
variable {n k : Nat}

private theorem compare (xs : List (Fin n)) (f g : Fin n → Nat)
    (h : ∀ i ∈ xs, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun i hi => h i (List.mem_cons_of_mem a hi)))

theorem strict (xs : List (Fin n)) (f g : Fin n → Nat)
    (h : ∀ i ∈ xs, f i ≤ g i) (i : Fin n) (hi : i ∈ xs) (lt : f i < g i) :
    total xs f < total xs g := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have tail := fun j hj => h j (List.mem_cons_of_mem a hj)
    rcases List.mem_cons.mp hi with e | m
    · subst i
      exact Nat.add_lt_add_of_lt_of_le lt (compare xs f g tail)
    exact Nat.add_lt_add_of_le_of_lt (h a (by simp)) (ih tail m)

private theorem append (xs ys : List (Fin n)) (f : Fin n → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total,List.cons_append,List.map_cons,List.sum_cons,
      Nat.add_assoc] at *; rw [ih]

variable (A : Matrix n)

def left (r j : Fin n) := A r j * per A
def right (k : Nat) (r j : Fin n) := A r j * (k * minor A [r] [j])

private theorem balance (xs : List (Fin n)) (B D : Fin n → Nat)
    (hb : total xs B = k) (hd : total xs (fun i => B i * D i) = per A) :
    total xs (fun i => B i * per A) = total xs (fun i => B i * (k * D i)) := by
  have eq (i : Fin n) : B i * per A = per A * B i := Nat.mul_comm _ _
  have e (i : Fin n) : B i * (k * D i) = k * (B i * D i) := Nat.mul_left_comm _ _ _
  unfold total at *
  simp only [eq, e, ← Column.scale, hb, hd]
  exact Nat.mul_comm _ _

theorem column (ha : Regular A k) (S T : List (Fin n)) (hp : (S ++ T).Perm (List.finRange n))
    (j : Fin n) :
    total S (fun r => left A r j) + total T (fun r => left A r j) =
    total S (fun r => right A k r j) + total T (fun r => right A k r j) := by
  rw [← append, ← append, total_perm hp, total_perm hp]
  exact balance A _ (fun r => A r j) (fun r => minor A [r] [j])
    (ha.2 j) ((balanced A).2 j)

theorem rows (ha : Regular A k) (S : List (Fin n)) :
    total (List.finRange n) (fun j => total S (fun r => left A r j)) =
    total (List.finRange n) (fun j => total S (fun r => right A k r j)) := by
  unfold total
  rw [← Column.exchange S _ (left A), ← Column.exchange S _ (right A k)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  exact balance A _ (A r) (fun j => minor A [r] [j])
    (ha.1 r) ((balanced A).1 r)

private theorem pure (S : List (Fin n)) (j : Fin n) (h : ¬∃ r ∈ S, 0 < A r j) :
    total S (fun r => left A r j) = total S (fun r => right A k r j) := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  have z := Nat.eq_zero_of_not_pos (fun p => h ⟨r,hr,p⟩)
  simp [left,right,z]

/-- An absent crossing pair forces a strict contribution on a mixed
column, with equality on every pure column. The sign is represented
without subtraction by comparing the two nonnegative sums. -/
theorem sign (ha : Regular A k) (S T : List (Fin n)) (hp : (S ++ T).Perm (List.finRange n))
    (j : Fin n)
    (no : ∀ u ∈ S, ∀ v ∈ T, 0 < A u j → 0 < A v j →
      k * minor A [u] [j] ≤ per A → per A ≤ k * minor A [v] [j] → False) :
    let L := total S (fun r => left A r j)
    let R := total S (fun r => right A k r j)
    L ≤ R ∧ (L < R ↔ (∃ u ∈ S, 0 < A u j) ∧ (∃ v ∈ T, 0 < A v j)) := by
  intro L R
  have bal := column A ha S T hp j
  by_cases inside : ∃ u ∈ S, 0 < A u j
  · by_cases outside : ∃ v ∈ T, 0 < A v j
    · suffices lt : L < R by exact ⟨Nat.le_of_lt lt, iff_of_true lt ⟨inside,outside⟩⟩
      obtain ⟨u,hu,pu⟩ := inside
      obtain ⟨v,hv,pv⟩ := outside
      by_cases low : ∃ r ∈ S, 0 < A r j ∧ k * minor A [r] [j] ≤ per A
      · obtain ⟨r,hr,pr,lr⟩ := low
        have h (s) (hs : s ∈ T) (p : 0 < A s j) : right A k s j < left A s j :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge (no r hr s hs pr p lr)) p
        have lt := strict T (fun s => right A k s j) (fun s => left A s j) (by
          intro s hs
          by_cases p : 0 < A s j
          · exact Nat.le_of_lt (h s hs p)
          simp [left,right,Nat.eq_zero_of_not_pos p]) v hv (h v hv pv)
        unfold L R
        omega
      · have h (r) (hr : r ∈ S) (p : 0 < A r j) : left A r j < right A k r j :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge (fun e => low ⟨r,hr,p,e⟩)) p
        apply strict S _ _ _ u hu (h u hu pu)
        intro r hr
        by_cases p : 0 < A r j
        · exact Nat.le_of_lt (h r hr p)
        simp [left,right,Nat.eq_zero_of_not_pos p]
    · rw [pure (k := k) A T j outside] at bal
      have eq : L = R := Nat.add_right_cancel bal
      simp [eq, outside]
  · have eq : L = R := pure A S j inside
    simp [eq, inside]

end CutSign

/-- Some shared column crosses the cut with normalized minors bracketing 1. -/
theorem cut_sign {n k : Nat} (A : Matrix n) (ha : Regular A k) (S T : List (Fin n))
    (hp : (S ++ T).Perm (List.finRange n))
    (mixed : ∃ i u v, u ∈ S ∧ v ∈ T ∧ 0 < A u i ∧ 0 < A v i) :
    ∃ i u v, u ∈ S ∧ v ∈ T ∧ 0 < A u i ∧ 0 < A v i ∧
      k * minor A [u] [i] ≤ per A ∧ per A ≤ k * minor A [v] [i] := by
  apply Classical.byContradiction
  intro bad
  have all (j : Fin n) := CutSign.sign A ha S T hp j
    (fun u hu v hv pu pv lo hi => bad ⟨j,u,v,hu,hv,pu,pv,lo,hi⟩)
  obtain ⟨i,u,v,hu,hv,pu,pv⟩ := mixed
  have lt := (all i).2.mpr ⟨⟨u,hu,pu⟩,⟨v,hv,pv⟩⟩
  exact Nat.ne_of_lt (CutSign.strict (List.finRange n) _ _
    (fun j _ => (all j).1) i (Column.range_mem i) lt) (CutSign.rows A ha S)

end Minc
