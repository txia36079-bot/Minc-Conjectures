import PathStage
import MeanDirections

namespace Minc.Path
open Grid Kernel

theorem error_floor {R D x : Int} (hd : 0 < D) (h : bounded R (D*x)) :
    bounded (R/D) x := by
  rw [bounded_iff,Int.le_ediv_iff_mul_le hd,Int.mul_comm]
  exact (bounded_scaled_iff _ _ _ (Int.le_of_lt hd)).mp h

theorem error_cap {R D : Int} (hd : 0 < D) : D*(R/D) ≤ R := by
  rw [Int.mul_comm]
  exact Int.ediv_mul_le _ (Int.ne_of_gt hd)

variable {n k q ℓ W N t : Nat} {A B : Matrix n} {U V X : List (Fin n)}
    {e r T L c K : Int} {a b i j : Fin n}

theorem mean_scaled (F : (Fin n → Int) → Int) (zero : F (fun _ => 0) = 0)
    (add : ∀ x y, F (fun i => x i + y i) = F x + F y)
    {D R d : Int} (hr : 0 ≤ R) (pc : 0 < c) (den : c = (N:Int)*X.length)
    (hd : 0 ≤ d) (dc : d ≤ c)
    (h : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → bounded R (c*c*D*F (dir A i j)))
    (hi : i ∈ X) : bounded R (D*N*(d*F (meanDelta A X i))) := by
  have b := mean_delta_bound (fun x => c*c*D*F x)
    (by simp only [zero,Int.mul_zero]) (by intro x y; simp only [add,Int.mul_add]) A X R hr h i hi
  have p := Int.mul_nonneg (Int.ofNat_nonneg N) hd
  have z := Int.mul_le_mul_of_nonneg_right dc hr
  have u : (N:Int)*d*(X.length*R) ≤ c*c*R := by
    rw [show (N:Int)*d*(X.length*R) = c*(d*R) by rw [den]; ac_rfl,Int.mul_assoc c c R]
    exact Int.mul_le_mul_of_nonneg_left z (Int.le_of_lt pc)
  have l := Int.mul_le_mul_of_nonneg_left b.1 p
  have g := Int.mul_le_mul_of_nonneg_left b.2 p
  rw [Int.mul_neg] at l
  have eq : c*c*(D*N*(d*F (meanDelta A X i))) =
      (N:Int)*d*(c*c*D*F (meanDelta A X i)) := by ac_rfl
  constructor <;> apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pc pc)
  · rw [Int.mul_neg,eq]; exact Int.le_trans (Int.neg_le_neg u) l
  · rw [eq]; exact Int.le_trans g u

namespace Stage
variable (s : Stage A B U V k q ℓ W N t e r T L c)
include s

theorem group_data (side : X = U ∨ X = V) :
    X ⊆ U++V ∧ X.length = U.length ∧ 3 ≤ X.length ∧
    ∀ i ∈ X, ∀ j ∈ X, radius U V e r i j = e := by
  have l := s.cond.groups.left_size
  have g := s.cond.groups.right_size
  have p := s.cond.size
  rcases side with rfl|rfl
  · exact ⟨fun _ h => List.mem_append.mpr (.inl h),rfl,by omega,
      fun _ h _ k => if_pos (.inl ⟨h,k⟩)⟩
  · exact ⟨fun _ h => List.mem_append.mpr (.inr h),by omega,by omega,
      fun _ h _ k => if_pos (.inr ⟨h,k⟩)⟩

theorem dir_group (side : X = U ∨ X = V) (hj : j ∈ X) (hi : i ∈ X) :
    dir B j i = fun l => (((N-t)*X.length:Nat):Int)*dir A j i l := by
  rw [s.table]
  funext l
  simp only [dir,Schur.diff,Int.one_mul,row,Int.natCast_mul]
  exact meanPath_diff A N t s.cond.groups.distinct side hj hi

theorem mass_ref (side : X = U ∨ X = V) (hk : (10:Int)^80 ≤ K) :
    reference A B X ((K*((per A:Int)*c^n)*e*e)/((per A:Int)*per A*1*N)) 0 .mass := by
  obtain ⟨sub,len,size,rad⟩ := s.group_data side
  obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos (show 0 < X.length by omega)
  refine ⟨j,hj,?_⟩
  intro i hi ne
  let F := background B i j
  let d := (((N-t)*X.length : Nat):Int)
  have eq : H B i j (dir B j i) (meanDelta A X i) =
      d*F.K (dir A j i) (meanDelta A X i) := by
    rw [s.dir_group side hj hi]
    rw [show (fun l => d*dir A j i l) = Schur.diff d 0 (dir A j i) (dir A j i) by funext l; simp [Schur.diff]]
    simpa only [Schur.diff,Int.zero_mul,Int.sub_zero] using
      F.lin d 0 (dir A j i) (dir A j i) (meanDelta A X i)
  rw [eq]
  have hp := Int.ofNat_pos.mpr s.cond.hp
  have pn : 0 < (N:Int) := by have := s.mesh; omega
  have pc := s.pc
  have pe := s.cond.positive
  have pk : 0 < K := by omega
  have den : c = (N:Int)*X.length := by rw [len,s.denom]
  apply error_floor (Int.mul_pos (Int.mul_pos (Int.mul_pos hp hp) (by decide)) pn)
  apply mean_scaled (F.K (dir A j i)) _ _
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos pk (Int.mul_pos hp
      (Int.pow_pos pc))) pe) pe)) pc den (Int.ofNat_nonneg _) _ _ hi
  · have z := F.lin 0 0 (dir A j i) (dir A j i) (dir A j i)
    rw [F.symm]
    rw [show (fun _ => (0:Int)) = Schur.diff 0 0 (dir A j i) (dir A j i) by funext l; simp [Schur.diff]]
    simpa [Schur.diff] using z
  · intro x y
    rw [F.symm _ (fun l => x l+y l),F.symm _ x,F.symm _ y]
    rw [show (fun l => x l+y l) = Schur.diff 1 (-1) x y by funext l; simp [Schur.diff,Int.sub_neg]]
    simpa [Schur.diff,Int.sub_neg] using F.lin 1 (-1) x y (dir A j i)
  · rw [den,← Int.natCast_mul]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  · intro a ha b hb _
    have h := s.pair (sub hi) (sub hj) ne (sub hj) (sub hi) (sub ha) (sub hb)
    rw [rad _ hj _ hi,rad _ ha _ hb] at h
    have m := (s.cond.box_mass s.drift s.precision pc).2
    have q := Int.mul_pos hp (Int.pow_pos (m:=n) pc)
    have u := Int.mul_le_mul_of_nonneg_right hk (Int.le_of_lt q)
    have g : 10^71*(per B:Int) ≤ K*((per A:Int)*c^n) := by omega
    have y := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right g
      (Int.le_of_lt pe)) (Int.le_of_lt pe)
    rw [Int.mul_one,show c*c*((per A:Int)*per A) = c*per A*(c*per A) by ac_rfl]
    exact ⟨Int.le_trans (Int.neg_le_neg y) h.1,Int.le_trans h.2 y⟩

theorem mass_error (hk : (10:Int)^80 ≤ K) :
    let R := scale A U V e r .mass * c^degree (Index.mass (n:=n))
    let P := (per A:Int)
    let z := pathFactor A .mass
    ∃ E H : Int, 0 ≤ E ∧ 0 ≤ H ∧ P*P*z*N*E ≤ K*R*e*e ∧ P*z*N*H ≤ K*R*e ∧
      reference A B U E H .mass ∧ reference A B V E H .mass := by
  have hp := Int.ofNat_pos.mpr s.cond.hp
  have pn : 0 < (N:Int) := by have := s.mesh; omega
  have pe := s.cond.positive
  have pk : 0 < K := by omega
  have p := Int.mul_pos (Int.mul_pos (Int.mul_pos hp hp) (show (0:Int)<1 by decide)) pn
  have g := Int.mul_pos (Int.mul_pos pk (Int.mul_pos hp (Int.pow_pos (m:=n) s.pc))) pe
  exact ⟨_,0,Int.ediv_nonneg (Int.le_of_lt (Int.mul_pos g pe)) (Int.le_of_lt p),
    Int.le_refl _,error_cap p,by rw [Int.mul_zero]; exact Int.le_of_lt g,
    s.mass_ref (.inl rfl) hk,s.mass_ref (.inr rfl) hk⟩
end Stage
end Minc.Path
