import Std

namespace Minc
variable {ι : Type} (xs : List ι) (f : ι → Int) (L : Int)

private theorem adjacent_count (hL : 0 < L) (N : Nat) :
    (xs.filter fun i => decide (0 ≤ f i ∧ f i < 3*L*N)).length +
    (xs.filter fun i => decide (3*L*N ≤ f i ∧ f i ≤ 3*L*N+2*L)).length ≤
    (xs.filter fun i => decide (0 ≤ f i ∧ f i < 3*L*(N+1:Int))).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have pos := Int.mul_nonneg (show 0 ≤ 3*L by omega) (Int.ofNat_nonneg N)
    have next : 3*L*(N+1:Int) = 3*L*N + 3*L := by rw [Int.mul_add, Int.mul_one]
    simp only [List.filter_cons, decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

/-- The prefix is half open. Its right endpoint is the first point available
to the next closed band, so boundary points are never counted twice. -/
theorem band_packing_product (hL : 0 < L) (N m k : Nat)
    (h : ∀ j : Nat, j < N → k ≤ 2*m*
      (xs.filter fun i => decide (3*L*j ≤ f i ∧ f i ≤ 3*L*j+2*L)).length) :
    k*N ≤ 2*m*(xs.filter fun i => decide (0 ≤ f i ∧ f i < 3*L*N)).length := by
  induction N with
  | zero => simp
  | succ N ih =>
    have bound := Nat.mul_le_mul_left (2*m) (adjacent_count xs f L hL N)
    rw [Nat.mul_add] at bound
    rw [Nat.mul_succ, Int.natCast_succ]
    exact Nat.le_trans (Nat.add_le_add (ih (fun j hj => h j (by omega)))
      (h N (by omega))) bound

private theorem widen (N : Nat) :
    (xs.filter fun i => decide (0 ≤ f i ∧ f i < 3*L*N)).length ≤
    (xs.filter fun i => decide (0 ≤ f i ∧ f i ≤ 3*L*N)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

/-- Packing disjoint bands into the full interval. The explicit positivity
of N rules out an empty family of bands when m is also zero. -/
theorem band_packing (hL : 0 < L) (N m k : Nat) (hm : 2*m ≤ N) (hN : 0 < N) (_hk : 0 < k)
    (h : ∀ j : Nat, j < N → k ≤ 2*m*
      (xs.filter fun i => decide (3*L*j ≤ f i ∧ f i ≤ 3*L*j+2*L)).length) :
    k ≤ (xs.filter fun i => decide (0 ≤ f i ∧ f i ≤ 3*L*N)).length := by
  apply Nat.le_trans _ (widen xs f L N)
  apply Nat.le_of_mul_le_mul_right _ hN
  exact Nat.le_trans (band_packing_product xs f L hL N m k h) (by
    rw [Nat.mul_comm _ N]
    exact Nat.mul_le_mul_right _ hm)

end Minc
