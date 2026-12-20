import Shuffle
import Laplace
namespace Minc.Sampling
variable {n : Nat}

/-- Selected rows are histograms of consecutive k-slot blocks. -/
def BlockRows (B : Matrix n) (k : Nat) : List (Fin n) → List Nat → Prop
  | [], _ => True
  | r :: rs, xs =>
    (∀ j : Fin n, B r j = copies (xs.take k) j.val) ∧ BlockRows B k rs (xs.drop k)

/-- Laplace expansion down the selected rows, keeping each unexpanded minor
as a single weight. Column words are ordered by the selection list. -/
def expandTerms (A : Matrix n) (rs cs : List (Fin n)) : List (Fin n) → List Term
  | [] => [(expand A rs cs, [])]
  | r :: rows => cs.flatMap fun j =>
      (expandTerms A (rs.erase r) (cs.erase j) rows).map fun t => (t.1, j.val :: t.2)

def matrixTerms (A : Matrix n) (rows : List (Fin n)) :=
  expandTerms A (List.finRange n) (List.finRange n) rows

theorem expandTerms_valid (A : Matrix n) (rs cs rows : List (Fin n)) (hc : cs.Nodup) :
    ∀ t ∈ expandTerms A rs cs rows,
      (t.2.Nodup ∧ t.2.length = rows.length) ∧
      (∀ a ∈ t.2, ∃ j ∈ cs, j.val = a) := by
  induction rows generalizing rs cs with
  | nil => simp [expandTerms]
  | cons r rows ih =>
    intro t ht
    rw [expandTerms] at ht
    obtain ⟨j, hj, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨⟨nd, len⟩, mem⟩ := ih _ _ (hc.erase j) u hu
    have fresh : j.val ∉ u.2 := by
      intro h
      obtain ⟨i, hi, eq⟩ := mem _ h
      exact (hc.mem_erase_iff.mp hi).1 (Fin.ext eq)
    refine ⟨⟨List.nodup_cons.mpr ⟨fresh, nd⟩, congrArg Nat.succ len⟩, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with e | h
    · exact ⟨j, hj, e.symm⟩
    · obtain ⟨i, hi, eq⟩ := mem _ h
      exact ⟨i, List.mem_of_mem_erase hi, eq⟩

theorem matrixTerms_valid (A : Matrix n) (rows : List (Fin n)) :
    ∀ t ∈ matrixTerms A rows, t.2.Nodup ∧ t.2.length = rows.length :=
  fun t ht => (expandTerms_valid A _ _ rows (range_nd n) t ht).1

private theorem agree (A B : Matrix n) (rs cs : List (Fin n))
    (eq : ∀ r ∈ rs, ∀ j, B r j = A r j) :
    expand B rs cs = expand A rs cs := by
  induction rs generalizing cs with
  | nil => rfl
  | cons r rs ih =>
    rw [expand, expand]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    rw [eq r (by simp), ih _ (fun s hs => eq s (by simp [hs]))]

private theorem total_sum {α : Type} (xs : List α) (f : α → Nat) :
    total xs f = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [total, ih]

theorem expand_shuffle (A B : Matrix n) (k : Nat) (rs cs rows : List (Fin n))
    (xs : List Nat) (hr : rs.Nodup) (hc : cs.Nodup) (nd : rows.Nodup)
    (sub : ∀ r ∈ rows, r ∈ rs)
    (outside : ∀ r ∈ rs, r ∉ rows → ∀ j, B r j = A r j)
    (blocks : BlockRows B k rows xs) :
    expand B rs cs = shuffleValue k (expandTerms A rs cs rows) xs := by
  induction rows generalizing rs cs xs with
  | nil =>
    rw [agree A B rs cs (fun r h => outside r h (by simp))]
    simp [shuffleValue, expandTerms, total, rowProduct]
  | cons r rows ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨head, tail⟩ := blocks
    have sub' : ∀ s ∈ rows, s ∈ rs.erase r := by
      intro s hs
      exact hr.mem_erase_iff.mpr ⟨by intro e; subst s; contradiction, sub s (by simp [hs])⟩
    have out' : ∀ s ∈ rs.erase r, s ∉ rows → ∀ j, B s j = A s j := by
      intro s hs h
      obtain ⟨ne, mem⟩ := hr.mem_erase_iff.mp hs
      exact outside s mem (by simp [ne, h])
    rw [expand_row B rs cs r (sub _ (by simp)) hc, ← total_sum, shuffleValue, expandTerms,
        total_flatMap]
    apply total_congr
    intro j _
    rw [head, ih _ _ _ (hr.erase r) (hc.erase j) nd sub' out' tail, total_map,
        shuffleValue, ← total_lmul]
    apply total_congr
    intro t _
    rw [rowProduct, block, Nat.mul_left_comm]

theorem per_shuffle (A B : Matrix n) (k : Nat) (rows : List (Fin n)) (xs : List Nat)
    (nd : rows.Nodup) (outside : ∀ r, r ∉ rows → ∀ j, B r j = A r j)
    (blocks : BlockRows B k rows xs) :
    per B = shuffleValue k (matrixTerms A rows) xs :=
  expand_shuffle A B k _ _ rows xs (range_nd n) (range_nd n) nd
    (fun r _ => Laplace.member r) (fun r _ => outside r) blocks


/-- Repeat the whole pool once per selected row for the undivided average. -/
def stack (pool : List Nat) : Nat → List Nat
  | 0 => []
  | m+1 => pool ++ stack pool m

theorem stacked_blocks (B : Matrix n) (rows : List (Fin n)) (pool : List Nat)
    (inside : ∀ r ∈ rows, ∀ j : Fin n, B r j = copies pool j.val) :
    BlockRows B pool.length rows (stack pool rows.length) := by
  induction rows with
  | nil => trivial
  | cons r rows ih =>
    simp only [List.length_cons, stack, BlockRows, List.take_left, List.drop_left]
    exact ⟨inside r (by simp), ih (fun s hs => inside s (by simp [hs]))⟩

theorem stacked_product (pool w : List Nat) :
    rowProduct pool.length w (stack pool w.length) = product pool w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.length_cons, stack, rowProduct, block, List.take_left, List.drop_left,
      ih, product]

/-- Replacing selected rows by the common pooled counts gives the exact
numerator for the mean-row permanent, clearing one factor per selected row. -/
theorem per_pooled (A B : Matrix n) (rows : List (Fin n)) (pool : List Nat)
    (nd : rows.Nodup) (outside : ∀ r, r ∉ rows → ∀ j, B r j = A r j)
    (inside : ∀ r ∈ rows, ∀ j : Fin n, B r j = copies pool j.val) :
    per B = avgNum pool (matrixTerms A rows) := by
  rw [per_shuffle A B pool.length rows _ nd outside (stacked_blocks B rows pool inside)]
  unfold shuffleValue avgNum
  apply total_congr
  intro t ht
  rw [← (matrixTerms_valid A rows t ht).2, stacked_product]


/-- The full permanent expectation, with all denominators cleared. Here U is
the matrix of pooled counts, so the averaged permanent is per U / m^m. -/
theorem permanent_expectation (A U : Matrix n) (move : List Nat → Matrix n)
    (k : Nat) (rows : List (Fin n)) (pool : List Nat)
    (hk : 0 < k) (size : pool.length = rows.length * k) (nd : rows.Nodup)
    (fixedU : ∀ r, r ∉ rows → ∀ j, U r j = A r j)
    (pooled : ∀ r ∈ rows, ∀ j : Fin n, U r j = copies pool j.val)
    (fixed : ∀ xs ∈ shuffles pool, ∀ r, r ∉ rows → ∀ j, move xs r j = A r j)
    (blocks : ∀ xs ∈ shuffles pool, BlockRows (move xs) k rows xs) :
    total (shuffles pool) (fun xs => per (move xs)) * falling pool.length rows.length =
      per U * k ^ rows.length * (shuffles pool).length := by
  have val : total (shuffles pool) (fun xs => per (move xs)) =
      total (shuffles pool) (shuffleValue k (matrixTerms A rows)) := by
    apply total_congr
    intro xs h
    exact per_shuffle A _ k rows xs nd (fixed xs h) (blocks xs h)
  rw [val, ← count_draws, shuffle_law pool k rows.length _ hk size (matrixTerms_valid A rows),
      per_pooled A U rows pool nd fixedU pooled]
  unfold sampleNum avgNum
  apply congrArg (fun z => z * (shuffles pool).length)
  rw [total_mul]
  apply total_congr
  intro t ht
  obtain ⟨h, len⟩ := matrixTerms_valid A rows t ht
  rw [count_hits _ _ h, len]

end Minc.Sampling
