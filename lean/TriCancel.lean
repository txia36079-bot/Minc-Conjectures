import MeanCancel
import MeanShift
import MeanPath

namespace Minc.Kernel
open Stable Average
variable {n : Nat} (A B : Matrix n) (W : List (Fin n))

private theorem tri_mean_zero (rs : List (Fin n)) (d : Fin n → Int) :
    total W (fun s => tri B rs (List.finRange n) d d (meanDelta A W s)) = 0 := by
  let T := tri B rs (List.finRange n)
  have tz : T (fun _ => 0) d d = 0 := by simpa [T] using tri_scale B rs (List.finRange n) 0 d d d
  have add (l : List (Fin n)) :
      total l (fun s => T d d (meanDelta A W s)) =
        T (fun i => (l.map fun s => meanDelta A W s i).sum) d d := by
    induction l with
    | nil => simp [total,tz]
    | cons s l ih =>
      unfold T total at ih ⊢
      simp only [List.map_cons,List.sum_cons,ih,tri_add]
      rw [tri_rot B rs _ d d (meanDelta A W s) (range_nd n)]
  rw [add W]
  simp [meanDelta_sum,tz]

theorem tri_cancel (a b j : Fin n) (nd : W.Nodup) (_hj : j ∈ W)
    (hja : j ≠ a) (hjb : j ≠ b) (d : Fin n → Int) (E L : Int)
    (he : 0 ≤ E) (hl : 0 ≤ L)
    (out : ∀ s ∈ W, s ≠ j → s ≠ a → s ≠ b →
      let X := quart B (((rest a b).erase s).erase j) (List.finRange n)
        (Schur.diff 1 1 (row B j) (row B s)) d d (meanDelta A W s);
      -E ≤ X ∧ X ≤ E)
    (inside : ∀ s ∈ W, s ∈ [a,b] →
      let X := tri B ((rest a b).erase j) (List.finRange n) d d (meanDelta A W s);
      -L ≤ X ∧ X ≤ L) :
    let X := total (W.filter (fun s => decide (s ∉ [a,b])))
      (fun s => tri B ((rest a b).erase s) (List.finRange n) d d (meanDelta A W s))
    let M := (W.length:Int)*E+2*L;
    -M ≤ X ∧ X ≤ M := by
  apply Minc.mean_cancel W [a,b] nd _ _ E L he hl
    (tri_mean_zero A B W ((rest a b).erase j) d) _ inside
  intro s hs h
  by_cases eq : s = j
  · subst s; simp [he]
  have sa : s ≠ a := by intro e; exact h (by simp [e])
  have sb : s ≠ b := by intro e; exact h (by simp [e])
  rw [tri_shift B a b s j sa sb hja hjb eq]
  exact out s hs eq sa sb

end Minc.Kernel
