import MeanCancel
import MeanShift
import MeanPath

namespace Minc
open Kernel Average
variable {n : Nat}

def gradient (B : Matrix n) (s : Fin n) (d : Fin n → Int) : Int :=
  ((List.finRange n).map fun i => d i * (minor B [s] [i] : Int)).sum

theorem gradient_sub (B : Matrix n) (s j : Fin n) (hsj : s ≠ j) (d : Fin n → Int) :
    gradient B s d - gradient B j d = H B s j (Schur.diff 1 1 (row B j) (row B s)) d := by
  rw [← gradient_shift B s j hsj d]
  unfold gradient
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Int.mul_sub] at ih ⊢
    omega

theorem gradient_zero (A B : Matrix n) (W : List (Fin n)) (j : Fin n) :
    total W (fun s => gradient B j (meanDelta A W s)) = 0 := by
  have fact (l : List (Fin n)) (f : Fin n → Int) (c : Int) :
      (l.map fun i => f i*c).sum = (l.map f).sum*c := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,Int.add_mul,ih]
  unfold total gradient
  rw [Hessian.sum_exchange_int W (List.finRange n)
    (fun s i => meanDelta A W s i * (minor B [j] [i] : Int))]
  simp only [fact,meanDelta_sum,Int.zero_mul]
  generalize List.finRange n = l
  induction l <;> simp_all

theorem per_cancel (A B : Matrix n) (W : List (Fin n)) (nd : W.Nodup)
    (j : Fin n) (_hj : j ∈ W) (E : Int) (he : 0 ≤ E)
    (bound : ∀ s ∈ W, s ≠ j →
      let X := H B s j (Schur.diff 1 1 (row B j) (row B s)) (meanDelta A W s);
      -E ≤ X ∧ X ≤ E) :
    let X := total W (fun s => gradient B s (meanDelta A W s));
    -((W.length:Int)*E) ≤ X ∧ X ≤ (W.length:Int)*E := by
  have r := mean_cancel W [] nd (fun s => gradient B s (meanDelta A W s))
    (fun s => gradient B j (meanDelta A W s)) E 0 he (by decide)
    (gradient_zero A B W j) (by
      intro s hs _
      by_cases e : s = j
      · subst s; simp only [Int.sub_self]; omega
      rw [gradient_sub B s j e]
      exact bound s hs e) (by simp)
  have eq : W.filter (fun _ => true) = W := List.filter_eq_self.mpr (by simp)
  simpa [eq] using r

end Minc
