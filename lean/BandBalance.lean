import Balance
import BandCount

namespace Minc
open Cut
variable {n : Nat}

private theorem combine (xs : List (Fin n)) (k L : Nat) (f g h d : Fin n → Nat)
    (cmp : ∀ x ∈ xs, k * f x + L * g x ≤ k * h x + (2*L) * d x) :
    k * total xs f + L * total xs g ≤ k * total xs h + (2*L) * total xs d := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have top := cmp x (by simp)
    have tail := ih (fun y hy => cmp y (by simp [hy]))
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at tail ⊢
    omega

private theorem rotate_total (S T C : List (Fin n)) (f : Fin n → Fin n → Fin n → Nat) :
    total S (fun v => total T (fun w => total C (f v w))) =
    total C (fun j => total S (fun v => total T (fun w => f v w j))) := by
  have inner (v : Fin n) :
      total T (fun w => total C (f v w)) = total C (fun j => total T (fun w => f v w j)) :=
    Laplace.exchange T C (f v)
  simp only [inner]
  exact Laplace.exchange S C (fun v j => total T (fun w => f v w j))

private theorem filter_total (xs : List (Fin n)) (b : Fin n → Bool) (f : Fin n → Nat) :
    total (xs.filter b) f = total xs (fun v => if b v then f v else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : b x <;> simp [total,h] at ih ⊢ <;> exact ih

private theorem masked_pairs (S T : List (Fin n)) (b : Fin n → Bool) (a : Fin n → Nat) :
    total S (fun v => total T (fun w => if b v && b w then a v * a w else 0)) =
    pairs (S.filter b) (T.filter b) a := by
  unfold pairs
  rw [filter_total]
  apply congrArg (total S)
  funext v
  cases h : b v
  · simp only [Bool.false_and,Bool.false_eq_true,if_false]
    clear h
    induction T with
    | nil => rfl
    | cons w T ih => simpa [total] using ih
  · simp [filter_total]

/-- Balance of the two directed cut sums forces at least half of the
weighted pairs into the indicated band. -/
theorem band_balance (A : Matrix n) {k : Nat} (ha : Regular A k) (p b : Fin n → Bool)
    (L : Nat) (hL : 0 < L)
    (h : ∀ v ∈ (List.finRange n).filter p,
      ∀ w ∈ (List.finRange n).filter (fun x => !p x), ∀ j,
      0 < A v j → 0 < A w j →
        k*minor A [w] [j] + L ≤ k*minor A [v] [j] + (if b v && b w then 2*L else 0)) :
    let C := List.finRange n
    let S := C.filter p
    let T := C.filter (fun x => !p x)
    total C (fun j => pairs S T (fun t => A t j)) ≤
      2 * total C (fun j => pairs (S.filter b) (T.filter b) (fun t => A t j)) := by
  intro C S T
  let a := fun v w j => A v j * A w j
  let d := fun v w j => if b v && b w then a v w j else 0
  let f := fun v w j => a v w j * minor A [w] [j]
  let g := fun v w j => a v w j * minor A [v] [j]
  let sum3 := fun F : Fin n → Fin n → Fin n → Nat =>
    total S (fun v => total T (fun w => total C (F v w)))
  have eq : sum3 g = sum3 f := cut_balance A ha p
  have cmp : k*sum3 f + L*sum3 a ≤ k*sum3 g + (2*L)*sum3 d := by
    apply combine
    intro v hv
    apply combine
    intro w hw
    apply combine
    intro j _
    by_cases hvj : 0 < A v j
    · by_cases hwj : 0 < A w j
      · have point := Nat.mul_le_mul_left (a v w j) (h v hv w hw j hvj hwj)
        cases e : b v && b w <;>
          simpa only [f,g,d,e,if_true,if_false,Bool.false_eq_true,Nat.mul_zero,
            Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using point
      simp [a,d,f,g,Nat.eq_zero_of_not_pos hwj]
    simp [a,d,f,g,Nat.eq_zero_of_not_pos hvj]
  rw [eq] at cmp
  have rest : L*sum3 a ≤ (2*L)*sum3 d := by omega
  rw [Nat.mul_comm 2 L,Nat.mul_assoc] at rest
  have cut := Nat.le_of_mul_le_mul_left rest hL
  unfold sum3 at cut
  rw [rotate_total S T C a,rotate_total S T C d] at cut
  have mask (j) : total S (fun v => total T (fun w => d v w j)) =
      pairs (S.filter b) (T.filter b) (fun t => A t j) :=
    masked_pairs S T b (fun t => A t j)
  simp only [mask] at cut
  exact cut

end Minc
