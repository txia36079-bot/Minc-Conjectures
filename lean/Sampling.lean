import Std

/-!
Section 3. Exact sampling correction for labelled copies, in natural arithmetic.
We expose the marked slots (one per resampled row) first. A list of column
labels represents the remaining pool. Summing over the list, including duplicate
occurrences, implements the multiplicity of each possible next label.
-/
namespace Minc.Sampling

def total {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + total rest f

theorem total_mul {α : Type} (xs : List α) (f : α → Nat) (b : Nat) :
    total xs f * b = total xs (fun x => f x * b) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, Nat.add_mul, ih]

def copies (xs : List Nat) (a : Nat) := total xs (fun x => if x = a then 1 else 0)

def removeOne (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: removeOne a xs

theorem other (a b : Nat) (h : a ≠ b) (xs : List Nat) :
    copies (removeOne a xs) b = copies xs b := by
  unfold copies
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x = a
    · subst x
      simp [removeOne, total, h]
    · simp [removeOne, total, e, ih]

def product (pool : List Nat) : List Nat → Nat
  | [] => 1
  | a :: w => copies pool a * product pool w

theorem product_other (pool : List Nat) (a : Nat) (w : List Nat) (h : a ∉ w) :
    product (removeOne a pool) w = product pool w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.mem_cons, not_or] at h
    rw [product, product, other a b h.1, ih h.2]

/-- Number of ordered successful draws without replacement. -/
def hits (pool : List Nat) : List Nat → Nat
  | [] => 1
  | a :: w => total pool (fun x => if x = a then hits (removeOne x pool) w else 0)

/-- A permutation term asks for distinct labels. Therefore drawing any requested
label never depletes any later requested label. -/
theorem count_hits (pool w : List Nat) (h : w.Nodup) :
    hits pool w = product pool w := by
  induction w generalizing pool with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := List.nodup_cons.mp h
    rw [hits, product, copies, total_mul]
    apply congrArg (total pool)
    funext x
    by_cases e : x = a
    · subst x
      simp [ih _ hw, product_other pool a w ha]
    · simp [e]

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => n * falling (n - 1) d

def draws (pool : List Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => total pool (fun x => draws (removeOne x pool) d)

theorem length_remove (pool : List Nat) (x : Nat) (h : x ∈ pool) :
    (removeOne x pool).length = pool.length - 1 := by
  induction pool with
  | nil => simp at h
  | cons a xs ih =>
    by_cases e : a = x
    · simp [removeOne, e]
    · have hx : x ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      have hp := List.length_pos_of_mem hx
      simp only [removeOne, if_neg e, List.length_cons, ih hx]
      omega

theorem total_const (xs : List Nat) (f : Nat → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x = c) : total xs f = xs.length * c := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    rw [total, h a (by simp), ih (fun x hx => h x (by simp [hx])),
        List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem count_draws (pool : List Nat) (m : Nat) :
    draws pool m = falling pool.length m := by
  induction m generalizing pool with
  | zero => rfl
  | succ d ih =>
    rw [draws, falling]
    apply total_const
    intro x hx
    rw [ih, length_remove pool x hx]

/-- Each permutation gives the product on unchanged rows and the ordered list
of requested columns on the m changed rows. -/
abbrev Term := Nat × List Nat

/-- Numerator of the averaged-row permanent, denominator m^m. -/
def avgNum (pool : List Nat) (terms : List Term) : Nat :=
  total terms (fun t => t.1 * product pool t.2)

/-- Numerator in the marked-slot expansion of the expected permanent.
Each changed row has k choices of a marked slot. Denominator: draws pool m. -/
def sampleNum (pool : List Nat) (k : Nat) (terms : List Term) : Nat :=
  total terms (fun t => (t.1 * hits pool t.2) * k ^ t.2.length)

theorem correction (pool : List Nat) (k m : Nat) (terms : List Term)
    (size : pool.length = m * k)
    (valid : ∀ t ∈ terms, t.2.Nodup ∧ t.2.length = m) :
    sampleNum pool k terms * m ^ m = avgNum pool terms * pool.length ^ m ∧
    draws pool m = falling (m * k) m := by
  refine ⟨?_, by rw [count_draws, size]⟩
  unfold sampleNum avgNum
  induction terms with
  | nil => simp [total]
  | cons t ts ih =>
    obtain ⟨ht, hlen⟩ := valid t (by simp)
    have hr := ih (fun s hs => valid s (by simp [hs]))
    rw [total, total, Nat.add_mul, Nat.add_mul, hr, count_hits _ _ ht, hlen,
        Nat.mul_assoc (t.1 * product pool t.2), ← Nat.mul_pow, Nat.mul_comm k m, size]

theorem falling_pos {m n : Nat} (h : m ≤ n) : 0 < falling n m := by
  induction m generalizing n with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    rw [falling]
    exact Nat.mul_pos (by omega) (ih (by omega))

/-- The exact threshold needed instead of a qualitative decrease of the
averaged permanent. Both ratios are compared by clearing positive denominators. -/
theorem descent_iff (pool : List Nat) (k m P : Nat) (terms : List Term)
    (hm : 0 < m) (hk : 0 < k) (size : pool.length = m * k)
    (valid : ∀ t ∈ terms, t.2.Nodup ∧ t.2.length = m) :
    0 < draws pool m ∧
    (sampleNum pool k terms < P * draws pool m ↔
     avgNum pool terms * pool.length ^ m < P * falling (m * k) m * m ^ m) := by
  obtain ⟨num, den⟩ := correction pool k m terms size valid
  constructor
  · rw [den]
    apply falling_pos
    simpa using Nat.mul_le_mul_left m hk
  · rw [← Nat.mul_lt_mul_right (Nat.pow_pos (n := m) hm), num, den]

end Minc.Sampling

namespace Minc.Sampling

/-- The last step of Lemma 3.1. Duplicate outcomes carry their full
multiplicity, so a list may record the results of equally likely shuffles. -/
theorem exists_lt_of_mean_lt {α : Type} (outcomes : List α) (value : α → Nat)
    (P : Nat) (h : total outcomes value < P * outcomes.length) :
    ∃ x ∈ outcomes, value x < P := by
  induction outcomes with
  | nil => simp [total] at h
  | cons a xs ih =>
    by_cases ha : value a < P
    · exact ⟨a, by simp, ha⟩
    · rw [total, List.length_cons, Nat.mul_succ] at h
      obtain ⟨x, hx, lt⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem a hx, lt⟩

/-- From the exact threshold to a concrete admissible move. The equality
'law' states the outstanding link from a full shuffle enumeration to the
marked-slot marginal. It is written without division to allow repeated
matrices and different denominators. -/
theorem exists_improvement {α : Type}
    (pool : List Nat) (k m P : Nat) (terms : List Term)
    (hm : 0 < m) (hk : 0 < k) (size : pool.length = m * k)
    (valid : ∀ t ∈ terms, t.2.Nodup ∧ t.2.length = m)
    (outcomes : List α) (value : α → Nat) (admissible : α → Prop)
    (feasible : ∀ x ∈ outcomes, admissible x)
    (nonempty : 0 < outcomes.length)
    (law : total outcomes value * draws pool m = sampleNum pool k terms * outcomes.length)
    (threshold : avgNum pool terms * pool.length ^ m < P * falling (m * k) m * m ^ m) :
    ∃ x ∈ outcomes, admissible x ∧ value x < P := by
  obtain ⟨hd, iff_drop⟩ := descent_iff pool k m P terms hm hk size valid
  have h := Nat.mul_lt_mul_of_pos_right (iff_drop.mpr threshold) nonempty
  rw [← law, Nat.mul_right_comm P] at h
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_mean_lt outcomes value P ((Nat.mul_lt_mul_right hd).mp h)
  exact ⟨x, hx, feasible x hx, hlt⟩

end Minc.Sampling
