import Moves
import Update
import Balance
namespace Minc
open Update
variable {n : Nat} {A B : Matrix n} {u s i j : Fin n}
theorem update_expand (rs cs : List (Fin n)) (hr : rs.Nodup) (hc : cs.Nodup)
    (hu : u ∈ rs) (other : ∀ r, r ≠ u → B r = A r)
    (row : B u = move (A u) i j) (pos : 0 < A u i) :
    expand B rs cs + mass cs (fun c => expand A (rs.erase u) (cs.erase c)) i =
    expand A rs cs + mass cs (fun c => expand A (rs.erase u) (cs.erase c)) j := by
  have he (l : List (Fin n)) : expand B (rs.erase u) l = expand A (rs.erase u) l := by
    apply same
    intro r h
    exact other r (by intro e; subst r; exact hr.not_mem_erase h)
  rw [expand_row B rs cs u hu hc, expand_row A rs cs u hu hc]
  simp only [he]
  apply move_sum cs (A u) (B u) _ i j hc
  intro c
  rw [row]
  by_cases e : c = i
  · subst c; simp only [move, if_true]; omega
  · simp [move,e]

theorem update_per (other : ∀ r, r ≠ u → B r = A r)
    (row : B u = move (A u) i j) (pos : 0 < A u i) :
    per B + minor A [u] [i] = per A + minor A [u] [j] := by
  have d := range_nd n
  have h := update_expand _ _ d d (Laplace.member u) other row pos
  simp only [mass, Laplace.member, if_true] at h
  simpa only [per, minor, d.erase_eq_filter, List.contains_cons, List.contains_nil,
    Bool.or_false, bne] using h

theorem first_erase (A : Matrix n) (r c : Fin n) :
    minor A [r] [c] = expand A ((List.finRange n).erase r) ((List.finRange n).erase c) := by
  simp only [minor, (range_nd n).erase_eq_filter, List.contains_cons, List.contains_nil,
    Bool.or_false, bne]

theorem double_erase (a b : Fin n) :
    ((List.finRange n).erase a).erase b =
      (List.finRange n).filter fun r => ![a,b].contains r := by
  rw [((range_nd n).erase a).erase_eq_filter, (range_nd n).erase_eq_filter, List.filter_filter]
  simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.not_or,bne,Bool.and_comm]

theorem update_minors (other : ∀ r, r ≠ u → B r = A r)
    (row : B u = move (A u) i j) (pos : 0 < A u i) (hus : u ≠ s) (hij : i ≠ j) :
    minor B [s] [i] = minor A [s] [i] + minor A [u,s] [i,j] ∧
    minor B [s] [j] + minor A [u,s] [i,j] = minor A [s] [j] := by
  have d := range_nd n
  have mem (x y : Fin n) (e : x ≠ y) := (List.mem_erase_of_ne e).mpr (Laplace.member x)
  have h (c : Fin n) := update_expand _ _ (d.erase s) (d.erase c) (mem u s hus) other row pos
  have a := h i
  have b := h j
  simp only [mass, d.not_mem_erase, mem i j hij, mem j i hij.symm, if_false, if_true,
    Nat.add_zero] at a b
  rw [List.erase_comm s u] at a b
  rw [List.erase_comm j i] at b
  simp only [first_erase]
  simp only [double_erase] at a b
  exact ⟨a,b⟩

theorem swap_exact (hus : u ≠ s) (hij : i ≠ j) (hi : 0 < A u i) (hj : 0 < A s j) :
    per (swapMatrix A u s i j) + minor A [u] [i] + minor A [s] [j] =
    per A + minor A [u] [j] + minor A [s] [i] + 2 * minor A [u,s] [i,j] := by
  let B : Matrix n := fun r => if r = u then move (A u) i j else A r
  have o : ∀ r, r ≠ u → B r = A r := by intro r h; simp [B,h]
  have e : B u = move (A u) i j := by simp [B]
  have a := update_per o e hi
  have b := update_minors o e hi hus hij
  have p : 0 < B s j := by rwa [o s hus.symm]
  have c := update_per (A := B) (B := swapMatrix A u s i j) (j := i)
    (by intro r h; simp [swapMatrix,replaceRows,B,h])
    (by simp [swapMatrix,replaceRows,B,hus.symm]) p
  omega

/-- Equation (1), multiplied by P/k. -/
theorem LocalMinimum.single_swap {k q : Nat} (h : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hus : u ≠ s) (hij : i ≠ j) (hi : 0 < A u i) (hj : 0 < A s j) :
    minor A [u] [i] + minor A [s] [j] ≤
    minor A [u] [j] + minor A [s] [i] + 2 * minor A [u,s] [i,j] := by
  have := h.swap_le hq hus hi hj
  have eq := swap_exact hus hij hi hj
  omega

theorem LocalMinimum.delta_upper {k q : Nat} (h : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hus : u ≠ s) (hij : i ≠ j) (hi : 0 < A u i) (hj : 0 < A s j) :
    deltaNum A k u s i j ≤ (k : Int)^2 * (2 * (minor A [u,s] [i,j] : Int)) := by
  have := h.single_swap hq hus hij hi hj
  dsimp only [deltaNum]
  apply Int.mul_le_mul_of_nonneg_left
  · omega
  · rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]
    exact Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
end Minc
