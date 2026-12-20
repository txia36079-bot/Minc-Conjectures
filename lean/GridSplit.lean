import GridSlots
import VariationSplit
import TriCancel
import HessianCancel
namespace Minc
open Grid Kernel Stable Average
variable {n : Nat} (A : Matrix n) (U V : List (Fin n))

theorem delta_split (nd : (U++V).Nodup) (p : Fin n → Bool)
    (F : Fin n → (Fin n → Int) → Int) (zero : ∀ s, F s (fun _ => 0) = 0) :
    total ((List.finRange n).filter p) (fun s => F s (pathDelta A U V s)) =
      total (U.filter p) (fun s => F s (meanDelta A U s)) +
      total (V.filter p) (fun s => F s (meanDelta A V s)) := by
  have filter (xs : List (Fin n)) (f : Fin n → Int) :
      total (xs.filter p) f = total xs (fun i => if p i then f i else 0) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      unfold total at *
      by_cases a : p i = true <;> simp [a,ih]
  let f := fun s => if p s then F s (pathDelta A U V s) else 0
  have outside (s : Fin n) (hs : s ∉ U ++ V) : f s = 0 := by
    obtain ⟨hu,hv⟩ := not_or.mp (mt List.mem_append.mpr hs)
    simp [f,show pathDelta A U V s = fun _ => 0 by funext j; simp [pathDelta,hu,hv],zero]
  rw [filter,filter,filter,restrict_rows _ nd f outside,append_rows]
  congr 1
  · unfold total
    congr 1
    apply List.map_congr_left
    intro s hs
    unfold f
    rw [show pathDelta A U V s = meanDelta A U s by funext j; simp [pathDelta,hs]]
  · unfold total
    congr 1
    apply List.map_congr_left
    intro s hs
    have no : s ∉ U := fun h => (List.pairwise_append.mp nd).2.2 s h s hs rfl
    unfold f
    rw [show pathDelta A U V s = meanDelta A V s by funext j; simp [pathDelta,hs,no]]

def gradChange (B : Matrix n) (W : List (Fin n)) (b : Fin n) (d : Fin n → Int) :=
  total (W.filter fun s => decide (s ≠ b)) (fun s => H B b s d (meanDelta A W s))

def formChange (B : Matrix n) (W : List (Fin n)) (a b : Fin n) (d : Fin n → Int) :=
  total (W.filter fun s => decide (s ∉ [a,b])) (fun s =>
    tri B ((rest a b).erase s) (List.finRange n) d d (meanDelta A W s))

theorem grad_taylor (nd : (U++V).Nodup) (b : Fin n) (d : Fin n → Int) :
    Taylor ((List.finRange n).erase b).length
      (fun N t => gradient (meanPath A U V N t) b d)
      (fun N t => gradChange A (meanPath A U V N t) U b d +
        gradChange A (meanPath A U V N t) V b d) := by
  have eq (B : Matrix n) := delta_split A U V nd (fun s => decide (s ≠ b))
    (fun s x => H B b s d x) (by
      intro s
      have g := (background B b s).lin 0 0 d d d
      change H B b s d (fun _ => 0) = 0
      rw [H,Hessian.form_symm]
      rw [show Schur.diff 0 0 d d = (fun _ => 0) by funext i; simp [Schur.diff]] at g
      simpa [Schur.diff,background_eval,H] using g)
  have erase : (List.finRange n).erase b = (List.finRange n).filter (fun s => decide (s ≠ b)) := by
    rw [(range_nd n).erase_eq_filter]
    apply List.filter_congr
    intro i hi
    by_cases h : i = b <;> simp [bne,h]
  have h := slot_taylor A U V _ _ d ((range_nd n).erase b) (range_nd n)
  have aux (B : Matrix n) :
      Variation.sum ((List.finRange n).erase b) (fun i =>
        Hessian.form B (((List.finRange n).erase b).erase i) (List.finRange n) d (pathDelta A U V i)) =
        gradChange A B U b d + gradChange A B V b d := by
    simp only [double_erase]
    rw [erase]
    exact eq B
  simp only [aux] at h
  simp only [gradient,first_erase]
  exact h

theorem hess_taylor (nd : (U++V).Nodup) (a b : Fin n) (d : Fin n → Int) :
    Taylor (rest a b).length (fun N t => H (meanPath A U V N t) a b d d)
      (fun N t => formChange A (meanPath A U V N t) U a b d +
        formChange A (meanPath A U V N t) V a b d) := by
  have eq (B : Matrix n) :
      Variation.sum (rest a b) (fun i =>
        tri B ((rest a b).erase i) (List.finRange n) d d (pathDelta A U V i)) =
        formChange A B U a b d + formChange A B V a b d := by
    have p : rest a b = (List.finRange n).filter (fun s => decide (s ∉ [a,b])) := by
      unfold rest
      apply List.filter_congr
      intro i hi
      simp
    have h := delta_split A U V nd (fun s => decide (s ∉ [a,b]))
      (fun s x => tri B ((rest a b).erase s) (List.finRange n) d d x) (by
        intro s
        simpa using tri_scale₃ B ((rest a b).erase s) (List.finRange n) 0 d d d (range_nd n))
    rw [← p] at h
    exact h
  have h := form_taylor A U V (rest a b) _ d d ((range_nd n).filter _) (range_nd n)
  simp only [eq] at h
  exact h
end Minc
