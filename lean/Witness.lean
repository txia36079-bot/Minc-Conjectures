import Overlap
import Descent
namespace Minc
variable {n k q : Nat} {A : Matrix n} {u s i : Fin n}

private theorem sum_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h a) ih

private theorem sum_lt {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x)
    (a : α) (ha : a ∈ l) (hlt : f a < g a) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with e | e
    · subst b; have := sum_le l f g h; omega
    · have := ih e; have := h b; omega

theorem zero_witness (h : Regular A k) (hn : k ≤ n) (hi : 2 ≤ A u i) :
    ∃ s, A s i = 0 := by
  apply Classical.byContradiction
  intro bad
  have pos (r : Fin n) : 1 ≤ A r i := Nat.pos_of_ne_zero (fun e => bad ⟨r,e⟩)
  have g := sum_lt (List.finRange n) (fun _ => 1) (fun r => A r i) pos u (Laplace.member u) hi
  have ones (l : List (Fin n)) : (l.map fun _ => 1).sum = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  rw [ones, List.length_finRange, h.2] at g
  omega

theorem deficit_witness (h : Regular A k) (hi : A s i < A u i) :
    ∃ a, A u a < A s a := by
  apply Classical.byContradiction
  intro bad
  have g := sum_lt (List.finRange n) (A s) (A u)
    (fun j => Nat.le_of_not_lt (fun e => bad ⟨j,e⟩)) i (Laplace.member i) hi
  rw [h.1,h.1] at g
  omega

/-- The remaining analytic estimates on the selected row. The two
errors are measured in units of 1/P, without a fixed asymptotic rate. -/
def Nearby (A : Matrix n) (k : Nat) (u s i : Fin n) : Prop :=
  ∀ a, A u a < A s a → ∃ e f : Nat, e + f < per A ∧
    ((A u i : Int) - A u a + A s a) * per A ≤ deltaNum A k u s i a + e ∧
    (k : Int)^2 * (2 * (minor A [u,s] [i,a] : Int)) ≤ 2 * (per A : Int) + f

theorem no_nearby (h : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hi : 2 ≤ A u i) (hs : A s i = 0) : ¬ Nearby A k u s i := by
  intro near
  obtain ⟨a,ha⟩ := deficit_witness h.1 (show A s i < A u i by omega)
  have hus : u ≠ s := by intro eq; subst s; omega
  have hia : i ≠ a := by intro eq; subst a; omega
  obtain ⟨e,f,he,hl,hh⟩ := near a ha
  have hu := h.delta_upper hq hus hia (by omega) (by omega)
  have m : (3 : Int) ≤ (A u i : Int) - A u a + A s a := by omega
  have b := Int.mul_le_mul_of_nonneg_right m (Int.ofNat_nonneg (per A))
  omega

/-- The two remaining cases of the paper, expressed without normalized ratios. -/
def AnalyticCases : Prop :=
  ∀ q : Nat, 0 < q → ∃ K : Nat, 0 < K ∧ ∀ k n : Nat, K ≤ k → k ≤ n →
    ∀ A : Matrix n, LocalMinimum A k q → ∀ u i, 2 ≤ A u i →
      (∃ rows : List (Fin n), rows.Nodup ∧ 0 < rows.length ∧ q * rows.length ≤ k ∧
        ImprovesMean A k rows) ∨ (∃ s, A s i = 0 ∧ Nearby A k u s i)

theorem of_cases (cases : AnalyticCases) : SparseDescent ∧ LargeDegree := by
  suffices h : SparseDescent from ⟨h, of_sparse h⟩
  intro q hq
  obtain ⟨K,hK,step⟩ := cases q hq
  refine ⟨max K (q*2), Nat.lt_of_lt_of_le hK (Nat.le_max_left _ _), ?_⟩
  intro k n hk hn A ha bad
  have hk' := Nat.le_trans (Nat.le_max_left _ _) hk
  have size := Nat.le_trans (Nat.le_max_right _ _) hk
  apply Classical.byContradiction
  intro no
  have hm := (localMinimum_iff_no_drop A k q ha).mpr no
  apply bad
  intro u i
  apply Nat.le_of_not_lt
  intro hi
  rcases step k n hk' hn A hm u i hi with ⟨rs,nd,pos,hs,drop⟩ | ⟨s,hs,near⟩
  · exact hm.no_mean_drop (by omega) nd pos hs drop
  · exact no_nearby hm size hi hs near
end Minc
