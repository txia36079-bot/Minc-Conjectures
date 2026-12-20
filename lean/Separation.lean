import Overlap
import Tight
import BlockZero
namespace Minc
variable {n k q : Nat} {A : Matrix n}

def outside (S : List (Fin n)) := (List.finRange n).filter fun i => !S.contains i

theorem outside_mem {S : List (Fin n)} {i : Fin n} : i ∈ outside S ↔ i ∉ S := by
  simp [outside,Laplace.member]

theorem outside_nd (S : List (Fin n)) : (outside S).Nodup :=
  List.Nodup.sublist List.filter_sublist (range_nd n)

theorem length_cover {S T : List (Fin n)} (hs : S.Nodup) (h : ∀ i ∈ S, i ∈ T) :
    S.length ≤ T.length := by
  have eq (l : List (Fin n)) : (l.map fun _ => 1).sum = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  simpa only [eq] using Hall.cover (fun _ => 1) S T hs (fun i hi _ => h i hi)

theorem outside_length (S : List (Fin n)) (hs : S.Nodup) :
    S.length + (outside S).length = n := by
  let T := (List.finRange n).filter fun i => S.contains i
  have ht : T.Nodup := List.Nodup.sublist List.filter_sublist (range_nd n)
  have e : T.length = S.length := Nat.le_antisymm
    (length_cover ht (by simp [T,Laplace.member])) (length_cover hs (by simp [T,Laplace.member]))
  have h : (T ++ outside S).Perm (List.finRange n) :=
    List.filter_append_perm (fun i => S.contains i) _
  simpa only [List.length_append, e, List.length_finRange] using h.length_eq

theorem zero_sum (l : List (Fin n)) (f : Fin n → Nat) (h : ∀ j, f j = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,List.sum_cons,h,ih]

theorem no_block (hm : LocalMinimum A k q) (budget : q * 2 ≤ k)
    (hk : 2 ≤ k) (hp : 0 < per A)
    {R C : List (Fin n)} (hr : R.Nodup) (hc : C.Nodup) (hlen : R.length = C.length)
    (hz : ∀ r ∈ R, ∀ c, c ∉ C → A r c = 0)
    {u s : Fin n} (hu : u ∈ R) (hs : s ∉ R) : False := by
  have hsat := tight A hm.1 R C hr hc hlen hz
  have hlen' : (outside R).length = (outside C).length := by
    have := outside_length R hr
    have := outside_length C hc
    omega
  have hz' : ∀ r ∈ outside R, ∀ c, c ∉ outside C → A r c = 0 := by
    intro r h c e
    exact hsat r c (outside_mem.mp h) (Classical.byContradiction (fun z => e (outside_mem.mpr z)))
  have ho : overlapNum A u s = 0 := by
    apply zero_sum
    intro j
    by_cases e : j ∈ C
    · simp [hsat s j hs e]
    · have g := minor_zero_of_block (outside_nd R) (outside_nd C) hlen' hz'
        (show u ∉ outside R from fun t => outside_mem.mp t hu) (outside_mem.mpr e)
      simp [g]
  have ex : ∃ i, 0 < A u i := by
    apply Classical.byContradiction
    intro bad
    have z := zero_sum (List.finRange n) (A u) (fun i =>
      Nat.eq_zero_of_not_pos (fun p => bad ⟨i,p⟩))
    rw [hm.1.1] at z
    omega
  obtain ⟨i,hi⟩ := ex
  have mem : i ∈ C := Classical.byContradiction (fun e => Nat.ne_of_gt hi (hz u hu i e))
  have h := averaged_swap A u s i hm budget (by intro e; subst s; contradiction) hi
  simp only [ho,minor_zero_of_block hr hc hlen hz hs mem,Nat.zero_mul,Nat.zero_add] at h
  have le := Nat.mul_le_mul_left (minor A [u] [i]) hk
  rw [Nat.mul_comm 2] at h
  omega
end Minc

namespace Minc
variable {n k q : Nat} {A : Matrix n}

theorem deleted_hall (hm : LocalMinimum A k q) (budget : q * 2 ≤ k)
    (hk : 2 ≤ k) (hp : 0 < per A) (u i : Fin n)
    (S T : List (Fin n)) (hs : S.Nodup) (ht : T.Nodup)
    (sr : S ⊆ (List.finRange n).erase u) (tc : T ⊆ (List.finRange n).erase i)
    (edge : ∀ r ∈ S, ∀ c ∈ (List.finRange n).erase i, 0 < A r c → c ∈ T) :
    S.length ≤ T.length := by
  have su : u ∉ S := fun e => (range_nd n).not_mem_erase (sr e)
  have ti : i ∉ T := fun e => (range_nd n).not_mem_erase (tc e)
  have nd := List.nodup_cons.mpr ⟨ti,ht⟩
  have cover : ∀ r ∈ S, ∀ c, 0 < A r c → c ∈ i :: T := by
    intro r h c pos
    by_cases e : c = i
    · simp [e]
    · exact List.mem_cons_of_mem i (edge r h c
        ((List.mem_erase_of_ne e).mpr (Laplace.member c)) pos)
  have b := hall_bound A hm.1 (by omega) S _ hs nd cover
  apply Nat.le_of_not_lt
  intro bad
  have e : S.length = (i::T).length := by simp only [List.length_cons] at *; omega
  have z : ∀ r ∈ S, ∀ c, c ∉ i::T → A r c = 0 :=
    fun r h c hc => Nat.eq_zero_of_not_pos (fun p => hc (cover r h c p))
  cases S with
  | nil => simp at bad
  | cons a l => exact no_block hm budget hk hp hs nd e z (u := a) (by simp) su
end Minc
