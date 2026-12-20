import WordBridge
import Moves

namespace Minc.Sampling
variable {n k : Nat} {A B : Matrix n} {rows : List (Fin n)} {xs : List Nat}

def redistribute (A : Matrix n) (k : Nat) : List (Fin n) → List Nat → Matrix n
  | [], _ => A
  | r :: rs, x => fun a j =>
      if a = r then copies (x.take k) j.val else redistribute A k rs (x.drop k) a j

theorem redistribute_outside (A : Matrix n) (k : Nat) (rows : List (Fin n)) (xs : List Nat) :
    ∀ r, r ∉ rows → ∀ j, redistribute A k rows xs r j = A r j := by
  induction rows generalizing xs with
  | nil => intros; rfl
  | cons a rs ih =>
    intro r hr j
    simp only [List.mem_cons,not_or] at hr
    simp only [redistribute,if_neg hr.1,ih _ _ hr.2]

theorem redistribute_blocks (A : Matrix n) (k : Nat) (hr : rows.Nodup) (xs : List Nat) :
    BlockRows (redistribute A k rows xs) k rows xs := by
  have ext (rs : List (Fin n)) (ys : List Nat) (B C : Matrix n)
      (h : BlockRows B k rs ys) (he : ∀ r ∈ rs, ∀ j, C r j = B r j) :
      BlockRows C k rs ys := by
    induction rs generalizing ys with
    | nil => exact True.intro
    | cons r rs ih =>
      rw [BlockRows] at h ⊢
      exact ⟨fun j => (he r (by simp) j).trans (h.1 j),
        ih _ h.2 (fun a ha => he a (by simp [ha]))⟩
  induction rows generalizing xs with
  | nil => exact True.intro
  | cons a rs ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hr
    rw [BlockRows]
    refine ⟨by simp [redistribute],ext _ _ _ _ (ih hnd _) ?_⟩
    intro r hr j
    have ne : r ≠ a := fun e => hne (e ▸ hr)
    simp [redistribute,ne]

theorem total_to_sum {α : Type} (xs : List α) (f : α → Nat) :
    total xs f = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih]

private theorem split_rows (rs l : List (Fin n)) (hr : rs.Nodup) (hl : l.Nodup)
    (hs : ∀ r ∈ rs, r ∈ l) :
    ∃ tail, l.Perm (rs ++ tail) ∧ ∀ r ∈ tail, r ∉ rs := by
  induction rs generalizing l with
  | nil => exact ⟨l,by simp,by simp⟩
  | cons a rs ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hr
    have sub (r : Fin n) (h : r ∈ rs) : r ∈ l.erase a :=
      (List.mem_erase_of_ne (show r ≠ a from fun e => hne (e ▸ h))).mpr (hs r (by simp [h]))
    obtain ⟨tail,hp,ht⟩ := ih _ hnd (hl.erase a) sub
    refine ⟨tail,(List.perm_cons_erase (hs a (by simp))).trans (hp.cons a),?_⟩
    intro r hm
    have ne : r ≠ a := by
      intro e
      subst r
      exact hl.not_mem_erase (hp.mem_iff.mpr (by simp [hm]))
    simp [ne,ht r hm]

private theorem total_perm' {α : Type} {l m : List α} (h : l.Perm m) (f : α → Nat) :
    total l f = total m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [total,ih]
  | swap => simp [total]; omega
  | trans _ _ a b => exact a.trans b

private theorem histogram_bound (n : Nat) (xs : List Nat) :
    total (List.finRange n) (fun j => copies xs j.val) ≤ xs.length := by
  have one (a : Nat) : total (List.finRange n) (fun j => if a = j.val then 1 else 0) ≤ 1 := by
    by_cases h : a < n
    · let t : Fin n := ⟨a,h⟩
      have aux (l : List (Fin n)) :
          total l (fun j => if a = j.val then 1 else 0) = l.count t := by
        induction l with
        | nil => rfl
        | cons r l ih =>
          have iff : a = r.val ↔ r = t := ⟨fun e => Fin.ext e.symm,fun e => by rw [e]⟩
          simp [total,ih,List.count_cons,iff,Nat.add_comm]
      rw [aux,count_finRange_once]; decide
    · have he (j : Fin n) : a ≠ j.val := fun e => h (e.symm ▸ j.isLt)
      simp [he,total_zero]
  induction xs with
  | nil => simp [copies,total,total_zero]
  | cons a xs ih =>
    change total (List.finRange n) (fun j => (if a = j.val then 1 else 0) + copies xs j.val) ≤ _
    rw [total_add,List.length_cons]
    have := one a
    omega

private theorem block_sums (hb : BlockRows B k rows xs) (hl : xs.length = rows.length * k) :
    (∀ j : Fin n, total rows (fun r => B r j) = copies xs j.val) ∧
    (∀ r ∈ rows, total (List.finRange n) (B r) ≤ k) := by
  induction rows generalizing xs with
  | nil =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [e,total,copies]
  | cons a rs ih =>
    rw [BlockRows] at hb
    rw [List.length_cons,Nat.succ_mul] at hl
    obtain ⟨hcol,hrow⟩ := ih hb.2 (by rw [List.length_drop,hl,Nat.add_sub_cancel])
    constructor
    · intro j
      rw [total,hb.1,hcol]
      unfold copies
      rw [← total_append,List.take_append_drop]
    · intro r hr
      rcases List.mem_cons.mp hr with e | mem
      · subst r
        rw [show B a = fun j => copies (xs.take k) j.val from funext hb.1]
        exact Nat.le_trans (histogram_bound _ _) (by simp; omega)
      · exact hrow _ mem

private theorem saturated {α : Type} (l : List α) (f : α → Nat)
    (hb : ∀ a ∈ l, f a ≤ k) (he : total l f = l.length * k) :
    ∀ a ∈ l, f a = k := by
  have bound (t : List α) (h : ∀ a ∈ t, f a ≤ k) : total t f ≤ t.length * k := by
    induction t with
    | nil => simp [total]
    | cons a t ih =>
      rw [total,List.length_cons,Nat.succ_mul,Nat.add_comm (f a)]
      exact Nat.add_le_add (ih (fun r hr => h _ (by simp [hr]))) (h a (by simp))
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [total,List.length_cons,Nat.succ_mul] at he
    have ht : ∀ r ∈ l, f r ≤ k := fun r hr => hb _ (by simp [hr])
    have := bound l ht
    have := hb a (by simp)
    intro r hr
    rcases List.mem_cons.mp hr with e | mem
    · subst r; omega
    · exact ih ht (by omega) _ mem

private theorem transpose_total (l m : List (Fin n)) (D : Matrix n) :
    total l (fun i => total m (D i)) = total m (fun j => total l (fun i => D i j)) := by
  induction l with
  | nil => simp [total,total_zero]
  | cons a l ih => simp only [total,total_add,ih]

theorem redistribute_feasible (ha : Regular A k) (hr : rows.Nodup)
    (hl : xs.length = rows.length * k)
    (hc : ∀ j : Fin n, copies xs j.val = total rows (fun r => A r j)) :
    Regular (redistribute A k rows xs) k ∧
      changed A (redistribute A k rows xs) ≤ rows.length := by
  let B := redistribute A k rows xs
  change Regular B k ∧ changed A B ≤ rows.length
  have hB : BlockRows B k rows xs := redistribute_blocks A k hr xs
  have hout : ∀ r, r ∉ rows → ∀ j, B r j = A r j := redistribute_outside A k rows xs
  obtain ⟨tail,hp,ht⟩ := split_rows rows (List.finRange n) hr (range_nd n)
    (fun r _ => Laplace.member r)
  obtain ⟨hcol,hrow⟩ := block_sums hB hl
  have eq (j : Fin n) : total rows (fun r => B r j) = total rows (fun r => A r j) :=
    (hcol j).trans (hc j)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r
    by_cases hm : r ∈ rows
    · have he : total rows (fun a => total (List.finRange n) (B a)) = rows.length * k := by
        rw [transpose_total, total_congr _ (g := fun j => total rows (fun i => A i j))
          (fun j _ => eq j), ← transpose_total]
        rw [total_congr _ (g := fun _ => 1 * k)
          (fun i _ => by rw [total_to_sum,ha.1 i,Nat.one_mul])]
        rw [← total_mul, total_one]
      rw [← total_to_sum]
      exact saturated rows _ hrow he r hm
    · rw [show B r = A r from funext (hout r hm)]
      exact ha.1 r
  · intro j
    have he : total tail (fun r => B r j) = total tail (fun r => A r j) :=
      total_congr tail (fun r h => hout r (ht r h) j)
    rw [← total_to_sum, ← ha.2 j, ← total_to_sum, total_perm' hp, total_perm' hp,
      total_append,total_append,eq,he]
  · let p := fun r => (List.finRange n).any fun j => A r j != B r j
    have ef : tail.filter p = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hm
      simp [p,hout r (ht r hm)]
    change ((List.finRange n).filter p).length ≤ _
    rw [(hp.filter p).length_eq,List.filter_append,ef,List.append_nil]
    exact List.length_filter_le _ _

theorem redistribution (ha : Regular A k) (hr : rows.Nodup)
    (hl : xs.length = rows.length * k)
    (hc : ∀ j : Fin n, copies xs j.val = total rows (fun r => A r j)) :
    ∃ B : Matrix n, Regular B k ∧ changed A B ≤ rows.length ∧
      BlockRows B k rows xs ∧ (∀ r, r ∉ rows → ∀ j, B r j = A r j) := by
  obtain ⟨hb,hs⟩ := redistribute_feasible ha hr hl hc
  exact ⟨redistribute A k rows xs,hb,hs,redistribute_blocks A k hr xs,
    redistribute_outside A k rows xs⟩

end Minc.Sampling
