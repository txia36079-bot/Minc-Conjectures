import PathConditions
import PathEnd
import Selection

namespace Minc.Path
variable {n k q ℓ W : Nat} {A : Matrix n} {U V : List (Fin n)} {e r T L : Int}

theorem endpoint (h : Conditions A U V k q ℓ W e r L)
    (step : ∀ N t : Nat, t < N →
      Drift A (meanPath A U V N t) U V e r T ((N:Int)*U.length) →
      SmallStep A (meanPath A U V N t) U V e r T ((N:Int)*U.length) N) :
    Drift A (meanPath A U V 1 1) U V e r T U.length := by
  have g := h.groups
  have size := g.left_size.trans g.right_size.symm
  have pos : 0 < U.length := by rw [g.left_size]; have := h.size; omega
  obtain ⟨K,ok⟩ := propagate A U V e r T g.distinct size pos h.hp h.positive h.pr step
  exact drift_end A U V (K+1) (by omega) (ok _ (by omega) _ (Nat.le_refl _))

def StepEstimate (W : Nat) : Prop :=
  ∀ T : Nat, 1000 ≤ T → ∃ J : Nat, 1000 ≤ J ∧
    ∀ {n k q ℓ : Nat} {A : Matrix n} {U V : List (Fin n)} {e r L : Int},
    (J:Int) ≤ L → Conditions A U V k q ℓ W e r L → ∀ N t : Nat, t < N →
    Drift A (meanPath A U V N t) U V e r T ((N:Int)*U.length) →
    SmallStep A (meanPath A U V N t) U V e r T ((N:Int)*U.length) N

def EndpointDrop (W : Nat) : Prop :=
  ∀ R : Nat, 0 < R → ∃ M T : Nat, 10^6 ≤ M ∧ 1000 ≤ T ∧
    ∀ {n k q ℓ : Nat} {A : Matrix n} {U V : List (Fin n)} {u s : Fin n} {e r L : Int},
    Conditions A U V k q ℓ W e r L → (T:Int) ≤ L → k ≤ n → q*(2*ℓ) ≤ k →
    T*ℓ ≤ k → u ∈ U → s ∈ V →
    (M:Int)*per A*per A ≤ (ℓ:Int)*r*r →
    (ℓ:Int)*r*r ≤ (400000:Int)*M*per A*per A →
    r*r ≤ (R:Int)*gapNum A u s →
    Drift A (meanPath A U V 1 1) U V e r T U.length →
    ImprovesMean A k (U++V)

private theorem widen {h : Int} (g : GroupRows A U V ℓ h r) (le : h ≤ e) :
    GroupRows A U V ℓ e r := by
  refine ⟨g.distinct,g.left_size,g.right_size,?_,?_,g.across⟩
  · intro a ha b hb
    have := g.left_close a ha b hb
    unfold InBand at *
    omega
  · intro a ha b hb
    have := g.right_close a ha b hb
    unfold InBand at *
    omega

theorem groups_of_path (hw : 1000 ≤ W) (step : StepEstimate W) (drop : EndpointDrop W) :
    GroupDescentAt W := by
  intro R pr
  obtain ⟨M,T,hm,ht,finish⟩ := drop R pr
  obtain ⟨J,hj,advance⟩ := step T ht
  let L := J+T
  have hl : 1000 ≤ L := by unfold L; omega
  obtain ⟨D,hd,choose⟩ := path_floor M L (by omega) hl
  refine ⟨M,D+T,hm,by omega,?_⟩
  intro n k q ℓ A U V u s h r localMin hk hn budget groups hu hs pos cost cap ph tiny width lo up gap
  rw [Nat.add_mul] at cap
  have kp := localMin.overlap_lower (by omega) (by omega) u u
  rw [show overlapNum A u u = per A from (laplace_row A u).symm] at kp
  have hp : 0 < (per A:Int) := by omega
  have pr' := Int.lt_of_lt_of_le (Int.mul_pos (by omega) ph) tiny
  have width' := Int.le_trans (Int.mul_le_mul_of_nonneg_right
    (show (1000:Int) ≤ W by omega) (Int.le_of_lt pr')) width
  have size := path_size M (per A) r ℓ (by omega) lo width' hp pr'
  have dh := Int.le_trans (Int.mul_le_mul_of_nonneg_right
    (show (D:Int) ≤ ((D+T:Nat):Int) by omega) (Int.le_of_lt ph)) tiny
  obtain ⟨e,pe,he,fl,sep,small⟩ := choose k ℓ (by omega) pos (by omega)
    (per A) h r hp ph pr' (by omega) dh lo up
  have cond : Conditions A U V k q ℓ W e r L :=
    ⟨localMin,hk,budget,widen groups he,size,width,hw,fl,pe,by omega,sep,small⟩
  apply finish cond (by unfold L; omega) hn cost (by omega) hu hs lo up gap
  exact endpoint cond (advance (by unfold L; omega) cond)

theorem of_path (hw : 1000 ≤ W) (step : StepEstimate W) (drop : EndpointDrop W) :
    SparseDescent ∧ LargeDegree :=
  of_extreme_descent (extreme_of_groups_at W hw (groups_of_path hw step drop))

end Minc.Path
