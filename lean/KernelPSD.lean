import ColumnIdentity
import Lorentz

namespace Minc.Kernel
variable {n : Nat} (A : Matrix n) (u s t i : Fin n)

private theorem double_erase (a b : Fin n) :
    ((List.finRange n).erase a).erase b = rest a b := by
  have d := Column.range_nodup n
  rw [(d.erase a).erase_eq_filter, d.erase_eq_filter, List.filter_filter]
  unfold rest
  congr 1
  funext x
  by_cases xb : x = b <;> by_cases xa : x = a <;> simp [List.contains_cons, xa, xb] at *

private theorem drop_zero (xs : List (Fin n)) (f : Fin n → Int) (h : f i = 0) :
    (xs.map f).sum = ((xs.erase i).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x = i
    · subst x
      simp [h]
    rw [List.erase_cons_tail (by simpa using e)]
    simp only [List.map_cons,List.sum_cons,ih]

private theorem all_zero (xs : List (Fin n)) : (xs.map fun _ => (0 : Int)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem entry_weight (j l : Fin n) (hj : i ≠ j) (hl : i ≠ l) :
    entry A u s t i j l =
      (Hessian.weight A ((rest u s).erase t) ((List.finRange n).erase i) j l : Int) := by
  by_cases e : j = l
  · subst l
    simp [entry]
  simp only [entry, hj, hl, e, or_self, if_false, Hessian.weight, minor,
    double_erase i j, rest_erase]

theorem bilinear_form (x y : Fin n → Int) :
    bilinear A u s t i x y =
      Hessian.form A ((rest u s).erase t) ((List.finRange n).erase i) x y := by
  change ((List.finRange n).map fun j =>
    ((List.finRange n).map fun l => x j * y l * entry A u s t i j l).sum).sum = _
  rw [drop_zero i _ _ (by simp [entry, all_zero])]
  unfold Hessian.form
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [drop_zero i _ _ (by simp [entry])]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l hl
  have d := Column.range_nodup n
  rw [entry_weight A u s t i j l (fun e => d.not_mem_erase (e ▸ hj))
    (fun e => d.not_mem_erase (e ▸ hl))]

theorem deletion_length (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s) :
    ((List.finRange n).erase i).length = ((rest u s).erase t).length + 2 := by
  have h : s ∈ (List.finRange n).erase u :=
    (List.mem_erase_of_ne (Ne.symm hus)).mpr (Column.range_mem s)
  have e : (rest u s).length = n - 2 := by
    rw [← double_erase, List.length_erase_of_mem h, List.length_erase_of_mem (Column.range_mem u),
      List.length_finRange]
    omega
  have m := rest_mem htu hts
  have := List.length_pos_of_mem m
  rw [List.length_erase_of_mem m, List.length_erase_of_mem (Column.range_mem i),
    List.length_finRange]
  omega

/-- Section 5, equation (4), in the integer normalization P² M_t.
The only sign hypothesis is strict positivity of P g_t. -/
theorem schur_psd (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (hg : 0 < bilinear A u s t i (row A t) (row A t))
    (x : Fin n → Int) :
    0 ≤ schur A u s t i x x := by
  change 0 ≤ bilinear A u s t i (row A t) x * bilinear A u s t i (row A t) x -
    bilinear A u s t i (row A t) (row A t) * bilinear A u s t i x x
  simp only [bilinear_form] at hg ⊢
  exact Int.sub_nonneg_of_le (Hessian.reverse A _ _ ((Column.range_nodup n).erase i)
    (deletion_length u s t i hus htu hts) (row A t) x hg)

private theorem total_nonneg (l : List (Fin n)) (f : Fin n → Int)
    (h : ∀ j, 0 ≤ f j) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih => exact Int.add_nonneg (h a) ih

theorem row_nonneg : 0 ≤ bilinear A u s t i (row A t) (row A t) := by
  change 0 ≤ ((List.finRange n).map fun j =>
    ((List.finRange n).map fun l => row A t j * row A t l * entry A u s t i j l).sum).sum
  apply total_nonneg
  intro j
  apply total_nonneg
  intro l
  apply Int.mul_nonneg (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _))
  unfold entry
  split
  · exact Int.le_refl _
  · exact Int.ofNat_nonneg _

/-- Positivity of the denominator is needed for division, but not for
the unnormalized Schur inequality itself. -/
theorem schur_nonneg (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (x : Fin n → Int) : 0 ≤ schur A u s t i x x := by
  by_cases h : 0 < bilinear A u s t i (row A t) (row A t)
  · exact schur_psd A u s t i hus htu hts h x
  have e : 0 = bilinear A u s t i (row A t) (row A t) := by
    have := row_nonneg A u s t i
    omega
  · let a := bilinear A u s t i (row A t) x
    change 0 ≤ a * a - bilinear A u s t i (row A t) (row A t) * bilinear A u s t i x x
    rw [← e, Int.zero_mul, Int.sub_zero]
    by_cases ha : 0 ≤ a
    · exact Int.mul_nonneg ha ha
    have hn : 0 ≤ -a := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg hn hn

/-- Lemma 5.1's two seminorm estimates with the actual minor kernel. -/
theorem schur_bounds (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (x y : Fin n → Int) (L : Int)
    (hx : schur A u s t i x x ≤ L) (hy : schur A u s t i y y ≤ L) :
    schur A u s t i (Schur.diff 1 1 x y) (Schur.diff 1 1 x y) ≤ 4 * L ∧
    schur A u s t i (Schur.diff 1 (-1) x y) (Schur.diff 1 (-1) x y) ≤ 4 * L :=
  Schur.both_bounds (form A u s t i) (row A t) x y L
    (schur_nonneg A u s t i hus htu hts) hx hy

end Minc.Kernel
