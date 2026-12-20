import MeanCancel
import MeanShift
import MeanPath
import FormSum

namespace Minc.Kernel
open Average Stable
variable {n : Nat} (A B : Matrix n) (W : List (Fin n)) (b j : Fin n) (d : Fin n → Int)

theorem hessian_delta_zero :
    total W (fun s => H B b j d (meanDelta A W s)) = 0 := by
  let F := background B b j
  have h := Schur.K_sum_right F W (fun _ => 1) (meanDelta A W) d
  simp only [Int.one_mul,total,meanDelta_sum] at h
  have zero : (fun _ : Fin n => (0:Int)) = Schur.diff 0 0 d d := by
    funext i
    simp [Schur.diff]
  change (W.map fun s => F.K d (meanDelta A W s)).sum = 0
  rw [← h,zero,F.symm,F.lin]
  simp

theorem hessian_cancel (nd : W.Nodup) (_hj : j ∈ W) (hjb : j ≠ b)
    (E L : Int) (he : 0 ≤ E) (hl : 0 ≤ L)
    (outside : ∀ s ∈ W, s ≠ j → s ≠ b →
      Cubic.bounded E (tri B ((rest b s).erase j) (List.finRange n)
        (Schur.diff 1 1 (row B j) (row B s)) d (meanDelta A W s)))
    (inside : b ∈ W → Cubic.bounded L (H B b j d (meanDelta A W b))) :
    Cubic.bounded ((W.length:Int)*E+L)
      (total (W.filter fun s => decide (s ≠ b)) (fun s => H B b s d (meanDelta A W s))) := by
  let F := fun s => H B b s d (meanDelta A W s)
  let G := fun s => H B b j d (meanDelta A W s)
  have out (s) (hs : s ∈ W) (hb : s ∉ [b]) : Cubic.bounded E (F s-G s) := by
    by_cases h : s = j
    · subst s
      simp [F,G,Cubic.bounded,he]
    have hsb : s ≠ b := by simpa using hb
    unfold F G
    rw [hessian_shift B b s j hsb hjb h]
    exact outside s hs h hsb
  have ins (s) (hs : s ∈ W) (hb : s ∈ [b]) : Cubic.bounded L (G s) := by
    have : s = b := by simpa using hb
    subst s
    exact inside hs
  simpa [Cubic.bounded,F] using Minc.mean_cancel W [b] nd F G E L he hl
    (hessian_delta_zero A B W b j d) out ins

end Minc.Kernel
