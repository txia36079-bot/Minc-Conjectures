import Local
import Swap

namespace Minc
variable {n k q : Nat}

theorem count_finRange_once (i : Fin n) : (List.finRange n).count i = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.finRange_succ, List.count_cons]
    cases i using Fin.cases with
    | zero =>
      have hz : ((List.finRange n).map Fin.succ).count 0 = 0 := by
        generalize List.finRange n = l
        induction l with
        | nil => rfl
        | cons a l h => simp [List.count_cons,h]; exact Fin.succ_ne_zero a
      simp [hz]
    | succ i =>
      have he : ((List.finRange n).map Fin.succ).count i.succ = (List.finRange n).count i := by
        generalize List.finRange n = l
        induction l with
        | nil => rfl
        | cons a l h => simp [List.count_cons,h]
      simp [he, ih]; exact Ne.symm (Fin.succ_ne_zero i)

def replaceRows (A : Matrix n) (u s : Fin n) (x y : Fin n → Nat) : Matrix n :=
  fun r => if r = u then x else if r = s then y else A r

def move (x : Fin n → Nat) (i j : Fin n) : Fin n → Nat :=
  fun c => (x c - if c = i then 1 else 0) + (if c = j then 1 else 0)

def swapMatrix (A : Matrix n) (u s i j : Fin n) : Matrix n :=
  replaceRows A u s (move (A u) i j) (move (A s) j i)

variable {A : Matrix n} {u s i j : Fin n} {x y : Fin n → Nat}

private theorem filter_length_two (l : List (Fin n)) (p : Fin n → Bool)
    (h : ∀ r, r ≠ u → r ≠ s → p r = false) :
    (l.filter p).length ≤ l.count u + l.count s := by
  induction l with
  | nil => simp
  | cons r l ih =>
    by_cases hu : r = u
    · subst r
      cases hp : p u <;> simp [List.filter, hp, List.count_cons] <;> omega
    by_cases hs : r = s
    · subst r
      cases hp : p s <;> simp [List.filter, hp, List.count_cons] <;> omega
    simp [List.filter,h r hu hs,List.count_cons,hu,hs,ih]

theorem changed_replaceRows (A : Matrix n) (u s : Fin n) (x y : Fin n → Nat) :
    changed A (replaceRows A u s x y) ≤ 2 := by
  unfold changed
  apply Nat.le_trans (filter_length_two (u := u) (s := s) _ _ ?_)
  · rw [count_finRange_once,count_finRange_once]; decide
  · intro r hu hs
    simp [replaceRows,hu,hs]

private theorem col_balance (hus : u ≠ s) (j : Fin n) (l : List (Fin n)) :
    (l.map fun r => replaceRows A u s x y r j).sum + l.count u * A u j + l.count s * A s j =
    (l.map fun r => A r j).sum + l.count u * x j + l.count s * y j := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons,List.sum_cons,List.count_cons,Nat.add_mul]
    by_cases hu : r = u
    · subst r
      simp [hus,replaceRows] at ih ⊢
      omega
    by_cases hs : r = s
    · subst r
      simp [hu,replaceRows] at ih ⊢
      omega
    simp [hu,hs,replaceRows] at ih ⊢
    omega

theorem regular_replaceRows (ha : Regular A k) (hus : u ≠ s)
    (hx : ((List.finRange n).map x).sum = k) (hy : ((List.finRange n).map y).sum = k)
    (hc : ∀ c, A u c + A s c = x c + y c) :
    Regular (replaceRows A u s x y) k := by
  constructor
  · intro r
    unfold replaceRows
    split
    · exact hx
    · split
      · exact hy
      · exact ha.1 r
  · intro c
    have hb := col_balance (A := A) (x := x) (y := y) hus c (List.finRange n)
    rw [count_finRange_once,count_finRange_once,Nat.one_mul,Nat.one_mul,Nat.one_mul,
        Nat.one_mul,ha.2 c] at hb
    have := hc c
    omega

theorem LocalMinimum.replace_le (hm : LocalMinimum A k q) (hq : q * 2 ≤ k) (hus : u ≠ s)
    (hx : ((List.finRange n).map x).sum = k) (hy : ((List.finRange n).map y).sum = k)
    (hc : ∀ c, A u c + A s c = x c + y c) :
    per A ≤ per (replaceRows A u s x y) :=
  hm.2 _ (regular_replaceRows hm.1 hus hx hy hc)
    (Nat.le_trans (Nat.mul_le_mul_left _ (changed_replaceRows _ _ _ _ _)) hq)

theorem changed_swapMatrix (A : Matrix n) (u s i j : Fin n) :
    changed A (swapMatrix A u s i j) ≤ 2 :=
  changed_replaceRows _ _ _ _ _

theorem regular_swapMatrix (ha : Regular A k) (hus : u ≠ s)
    (hui : 0 < A u i) (hsj : 0 < A s j) :
    Regular (swapMatrix A u s i j) k := by
  obtain ⟨v,hv⟩ := Swap.split_row (A u) i hui
  obtain ⟨w,hw⟩ := Swap.split_row (A s) j hsj
  have moveEq (z : Fin n → Nat) (a b : Fin n) :
      move (Swap.plus z (Swap.unitRow a)) a b = Swap.plus z (Swap.unitRow b) := by
    funext c
    simp [move,Swap.plus,Swap.unitRow]
  unfold swapMatrix
  rw [hv,hw,moveEq,moveEq]
  apply regular_replaceRows ha hus
  · have h := ha.1 u
    rw [hv] at h
    exact (Swap.row_total _ v i j (count_finRange_once i) (count_finRange_once j)).symm.trans h
  · have h := ha.1 s
    rw [hw] at h
    exact (Swap.row_total _ w j i (count_finRange_once j) (count_finRange_once i)).symm.trans h
  · intro c
    rw [hv,hw]
    exact Swap.column_total v w i j c

theorem LocalMinimum.swap_le (hm : LocalMinimum A k q) (hq : q * 2 ≤ k) (hus : u ≠ s)
    (hui : 0 < A u i) (hsj : 0 < A s j) :
    per A ≤ per (swapMatrix A u s i j) :=
  hm.2 _ (regular_swapMatrix hm.1 hus hui hsj)
    (Nat.le_trans (Nat.mul_le_mul_left _ (changed_swapMatrix _ _ _ _ _)) hq)

end Minc
