import Sampling

/-!
Uniform labelled shuffles. A repeated label produces one list branch for each
remaining copy. The order in each output word is the order of exposure of the
slots. All completions of a prescribed prefix are counted with multiplicity.
-/
namespace Minc.Sampling

def words (pool : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d + 1 => pool.flatMap fun x => (words (removeOne x pool) d).map (x :: ·)

theorem total_congr {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [total, total, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem total_append {α : Type} (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

theorem total_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    total (xs.flatMap g) f = total xs (fun x => total (g x) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [total, total_append, ih]

theorem total_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [total, ih]

theorem total_one {α : Type} (xs : List α) : total xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih, Nat.add_comm]

theorem total_zero {α : Type} (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

theorem words_length (pool : List Nat) (d : Nat) :
    (words pool d).length = draws pool d := by
  induction d generalizing pool with
  | zero => rfl
  | succ d ih =>
    rw [← total_one, words, total_flatMap, draws]
    apply total_congr
    intro x _
    rw [total_one, List.length_map, ih]

def hasPrefix : List Nat → List Nat → Nat
  | [], _ => 1
  | _ :: _, [] => 0
  | a :: w, x :: xs => if x = a then hasPrefix w xs else 0

/-- An arbitrary ordered request, possibly with repeats, followed by d free slots. -/
theorem completion (pool w : List Nat) (d : Nat) :
    total (words pool (w.length + d)) (hasPrefix w) =
    hits pool w * falling (pool.length - w.length) d := by
  induction w generalizing pool with
  | nil =>
    simp [hasPrefix, hits, total_one, words_length, count_draws]
  | cons a w ih =>
    rw [List.length_cons, Nat.succ_add, words, total_flatMap, hits, total_mul]
    apply total_congr
    intro x hx
    rw [total_map]
    by_cases e : x = a
    · simp only [hasPrefix, if_pos e, ih, length_remove pool x hx, Nat.sub_sub,
        Nat.add_comm 1 w.length]
    · simp [hasPrefix, e, total_zero]

theorem falling_split (n m d : Nat) :
    falling n (m + d) = falling n m * falling (n - m) d := by
  induction m generalizing n with
  | zero => simp [falling]
  | succ m ih =>
    rw [Nat.succ_add, falling, falling, ih, Nat.mul_assoc,
        Nat.sub_sub, Nat.add_comm 1 m]

/-- Full random orders, each with one occurrence for each labelling of copies. -/
def shuffles (pool : List Nat) := words pool pool.length

theorem shuffle_length (pool : List Nat) (m : Nat) (hm : m ≤ pool.length) :
    (shuffles pool).length = draws pool m * falling (pool.length - m) (pool.length - m) := by
  unfold shuffles
  rw [words_length, count_draws, count_draws]
  exact (congrArg (falling pool.length) (Nat.add_sub_of_le hm).symm).trans
    (falling_split _ _ _)

theorem shuffle_prefix (pool w : List Nat) (hm : w.length ≤ pool.length) :
    total (shuffles pool) (hasPrefix w) =
    hits pool w * falling (pool.length - w.length) (pool.length - w.length) := by
  simpa only [Nat.add_sub_of_le hm, shuffles] using completion pool w (pool.length - w.length)


theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [total, total, total, ih]; omega

theorem total_lmul {α : Type} (xs : List α) (b : Nat) (f : α → Nat) :
    total xs (fun x => b * f x) = b * total xs f := by
  simp only [Nat.mul_comm b, total_mul]

theorem depleted (pool : List Nat) (x a : Nat) (hx : x ∈ pool) :
    copies (removeOne x pool) a + (if x = a then 1 else 0) = copies pool a := by
  by_cases e : x = a
  · subst x
    unfold copies
    induction pool with
    | nil => simp at hx
    | cons y ys ih =>
      by_cases hy : y = a
      · simp [removeOne, total, hy, Nat.add_comm]
      · simpa [removeOne, total, hy] using ih ((List.mem_cons.mp hx).resolve_left (Ne.symm hy))
  · simp [e, other x a e]

theorem matched (pool : List Nat) (a : Nat) (w : List Nat) (ha : a ∉ w) :
    total pool (fun x => (if x = a then 1 else 0) * product (removeOne x pool) w)
      = product pool (a :: w) := by
  rw [product, copies, total_mul]
  apply total_congr
  intro x _
  by_cases e : x = a
  · subst x; rw [product_other pool a w ha]
  · simp [e]

/-- An unconstrained draw consumes one of the labels. Summing over its
possible values leaves one free choice per unused position. -/
theorem free_draw (pool w : List Nat) (hw : w.Nodup) (h : w.length ≤ pool.length) :
    total pool (fun x => product (removeOne x pool) w) =
      (pool.length - w.length) * product pool w := by
  induction w with
  | nil => simp [product, total_one]
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := List.nodup_cons.mp hw
    rw [List.length_cons] at h
    have aux := total_add pool
      (fun x => product (removeOne x pool) (a :: w))
      (fun x => (if x = a then 1 else 0) * product (removeOne x pool) w)
    rw [matched pool a w ha] at aux
    have aux' : total pool (fun x => product (removeOne x pool) (a :: w) +
        (if x = a then 1 else 0) * product (removeOne x pool) w) =
        total pool (fun x => copies pool a * product (removeOne x pool) w) := by
      apply total_congr
      intro x hx
      rw [product, ← Nat.add_mul, depleted pool x a hx]
    rw [aux', total_lmul, ih hw (by omega), Nat.mul_left_comm, ← product] at aux
    rw [show pool.length - w.length = (pool.length - (a :: w).length) + 1 by
        rw [List.length_cons]; omega, Nat.succ_mul] at aux
    exact Nat.add_right_cancel aux.symm

def fact (n : Nat) := falling n n

def Moment (d : Nat) (w : List Nat) (c : Nat) (f : List Nat → Nat) : Prop :=
  ∀ pool : List Nat, pool.length = d →
    total (shuffles pool) f = product pool w * c * fact (d - w.length)

theorem shuffle_step (pool : List Nat) (f : List Nat → Nat) (d : Nat)
    (h : pool.length = d + 1) :
    total (shuffles pool) f =
      total pool (fun x => total (shuffles (removeOne x pool)) (fun xs => f (x :: xs))) := by
  unfold shuffles
  rw [h, words, total_flatMap]
  apply total_congr
  intro x hx
  rw [total_map, length_remove pool x hx, h]; rfl

def skip (f : List Nat → Nat) (xs : List Nat) := f xs.tail

theorem skip_moment {d w c f} (H : Moment d w c f) (hw : w.Nodup) (hd : w.length ≤ d) :
    Moment (d + 1) w c (skip f) := by
  intro pool h
  rw [shuffle_step pool _ d h]
  have aux : total pool (fun x => total (shuffles (removeOne x pool)) f) =
      total pool (fun x => product (removeOne x pool) w * c * fact (d - w.length)) := by
    apply total_congr
    intro x hx
    exact H _ (by rw [length_remove pool x hx, h]; rfl)
  change total pool (fun x => total (shuffles (removeOne x pool)) f) = _
  rw [aux, ← total_mul, ← total_mul, free_draw pool w hw (by omega), h,
      show d + 1 - w.length = d - w.length + 1 by omega,
      show fact (d - w.length + 1) = (d - w.length + 1) * fact (d - w.length) by
        unfold fact; rw [falling]; rfl]
  ac_rfl

def requireHead (a : Nat) (f : List Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = a then 1 else 0) * f xs

theorem require_moment {d w c f} (H : Moment d w c f) (a : Nat) (ha : a ∉ w) :
    Moment (d + 1) (a :: w) c (requireHead a f) := by
  intro pool h
  rw [shuffle_step pool _ d h, List.length_cons, Nat.succ_sub_succ,
      ← matched pool a w ha, total_mul, total_mul]
  apply total_congr
  intro x hx
  simp only [requireHead, total_lmul, H _ (by rw [length_remove pool x hx, h]; rfl), Nat.mul_assoc]

def block (a : Nat) (k : Nat) (f : List Nat → Nat) (xs : List Nat) :=
  copies (xs.take k) a * f (xs.drop k)

theorem drop_moment {d w c f} (H : Moment d w c f) (hw : w.Nodup)
    (hd : w.length ≤ d) (k : Nat) :
    Moment (d + k) w c (fun xs => f (xs.drop k)) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have g := skip_moment ih hw (by omega)
    have e : skip (fun xs => f (xs.drop k)) = fun xs => f (xs.drop (k+1)) := by
      funext xs; cases xs <;> simp [skip]
    rw [e] at g; exact g

theorem block_moment {d w c f} (H : Moment d w c f) (hw : w.Nodup)
    (hd : w.length ≤ d) (a : Nat) (ha : a ∉ w) (k : Nat) (hk : 0 < k) :
    Moment (d + k) (a :: w) (c * k) (block a k f) := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      have e : block a 1 f = requireHead a f := by
        funext xs
        cases xs <;> simp [block, copies, total, requireHead]
      rw [e, Nat.mul_one]
      exact require_moment H a ha
    | succ k ih =>
      have A := require_moment (drop_moment H hw hd (k + 1)) a ha
      have B := skip_moment (ih (by omega)) (List.nodup_cons.mpr ⟨ha,hw⟩)
        (by simp only [List.length_cons]; omega)
      intro pool h
      have eq : block a (k + 1 + 1) f = fun xs =>
          requireHead a (fun ys => f (ys.drop (k + 1))) xs + skip (block a (k + 1) f) xs := by
        funext xs
        cases xs <;> simp [block, copies, total, requireHead, skip, Nat.add_mul]
      rw [eq, total_add, A _ h, B _ h, Nat.mul_succ c (k+1), Nat.mul_add (product pool (a :: w)), Nat.add_mul,
          Nat.add_comm]; rfl

def rowProduct (k : Nat) : List Nat → List Nat → Nat
  | [] => fun _ => 1
  | a :: w => block a k (rowProduct k w)

theorem row_moment (k : Nat) (hk : 0 < k) (w : List Nat) (hw : w.Nodup) :
    Moment (w.length * k) w (k ^ w.length) (rowProduct k w) := by
  induction w with
  | nil =>
    intro pool h
    simp [rowProduct, total_one, shuffles, words_length, count_draws, h, fact, product, falling]
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := List.nodup_cons.mp hw
    rw [rowProduct, List.length_cons, Nat.succ_mul, Nat.pow_succ]
    exact block_moment (ih hw) hw (by simpa using Nat.mul_le_mul_left w.length hk) a ha k hk

/-- Evaluate the permutation expansion on one concrete shuffle. Each changed
row is the histogram of its own consecutive block of k shuffled labels. -/
def shuffleValue (k : Nat) (terms : List Term) (xs : List Nat) :=
  total terms (fun t => t.1 * rowProduct k t.2 xs)

theorem shuffle_total (pool : List Nat) (k m : Nat) (terms : List Term)
    (hk : 0 < k) (size : pool.length = m * k)
    (valid : ∀ t ∈ terms, t.2.Nodup ∧ t.2.length = m) :
    total (shuffles pool) (shuffleValue k terms) =
      sampleNum pool k terms * fact (pool.length - m) := by
  induction terms with
  | nil => rw [show sampleNum pool k [] = 0 from rfl, Nat.zero_mul]; exact total_zero (shuffles pool)
  | cons t ts ih =>
    obtain ⟨hw,hl⟩ := valid t (by simp)
    have H := row_moment k hk t.2 hw pool (by rw [hl, size])
    have E : shuffleValue k (t :: ts) = fun xs =>
        t.1 * rowProduct k t.2 xs + shuffleValue k ts xs := rfl
    rw [E, total_add, total_lmul, H, ih (fun x hx => valid x (by simp [hx]))]
    unfold sampleNum
    rw [total, Nat.add_mul, count_hits _ _ hw, hl, ← size]
    simp only [Nat.mul_assoc]

theorem shuffle_law (pool : List Nat) (k m : Nat) (terms : List Term)
    (hk : 0 < k) (size : pool.length = m * k)
    (valid : ∀ t ∈ terms, t.2.Nodup ∧ t.2.length = m) :
    total (shuffles pool) (shuffleValue k terms) * draws pool m =
      sampleNum pool k terms * (shuffles pool).length := by
  have hm : m ≤ pool.length := by rw [size]; simpa using Nat.mul_le_mul_left m hk
  rw [shuffle_total pool k m terms hk size valid, shuffle_length pool m hm,
      Nat.mul_right_comm, Nat.mul_assoc]
  rfl

theorem shuffle_improvement (pool : List Nat) (k m P : Nat) (terms : List Term)
    (hm : 0 < m) (hk : 0 < k) (size : pool.length = m * k)
    (valid : ∀ t ∈ terms, t.2.Nodup ∧ t.2.length = m)
    (threshold : avgNum pool terms * pool.length ^ m < P * falling (m * k) m * m ^ m) :
    ∃ xs ∈ shuffles pool, shuffleValue k terms xs < P := by
  have hne : 0 < (shuffles pool).length := by
    rw [shuffles, words_length, count_draws]
    exact falling_pos (Nat.le_refl _)
  obtain ⟨xs, hx, _, drop⟩ := exists_improvement pool k m P terms hm hk size valid
    (shuffles pool) (shuffleValue k terms) (fun _ => True) (by simp)
    hne (shuffle_law pool k m terms hk size valid) threshold
  exact ⟨xs, hx, drop⟩


/-- Reassembling the row blocks preserves the entire histogram of labels. -/
theorem shuffle_conservation (pool xs : List Nat) (h : xs ∈ shuffles pool) :
    xs.length = pool.length ∧ ∀ a, copies xs a = copies pool a := by
  unfold shuffles at h
  generalize e : pool.length = d at h ⊢
  induction d generalizing pool xs with
  | zero =>
    have hp := List.eq_nil_of_length_eq_zero e
    simp [words] at h
    simp [h, hp]
  | succ d ih =>
    rw [words] at h
    obtain ⟨x, hx, hs⟩ := List.mem_flatMap.mp h
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hl, hc⟩ := ih (removeOne x pool) ys (by rw [length_remove pool x hx, e]; rfl) hy
    refine ⟨by simp [hl], ?_⟩
    intro a
    change (if x = a then 1 else 0) + copies ys a = _
    rw [hc, Nat.add_comm, depleted pool x a hx]

end Minc.Sampling
