import PathGradient
import MeanDirections
import DirectionStart
namespace Minc.Path
open Grid Kernel
variable {n k q ℓ W N t : Nat} {A : Matrix n} {U V : List (Fin n)}
  {e r T L : Int} {a b : Fin n}

private theorem grad_diff (B : Matrix n) (a b : Fin n) (hab : a ≠ b) :
    gradient B b (dir B a b) = H B a b (row B a) (row B a) - per B := by
  let G := background B b a
  rw [← h_gradient B b a hab.symm,background_uu B a b hab]
  change G.K (row B a) (Schur.diff 1 1 (row B a) (row B b)) = _
  rw [G.symm,G.lin,Int.one_mul,Int.one_mul]
  rw [G.symm (row B b) (row B a)]
  simp only [G,background_eval,background_ss B b a hab.symm,background_su B b a hab.symm]

private theorem diag_bound (c P Q D K : Int) (hc : 0 < c) (hp : 0 < P)
    (cap : 2*K ≤ P*Q) (h : bounded (c*K) (c*P*(D-Q))) :
    Q ≤ 2*D ∧ D ≤ 2*Q := by
  rw [Int.mul_assoc c P, bounded_scaled_iff _ _ _ (Int.le_of_lt hc)] at h
  have e := (bounded_iff _ _).mpr (Int.le_of_mul_le_mul_left h hc)
  unfold bounded at e
  rw [Int.mul_sub] at e
  constructor <;> apply Int.le_of_mul_le_mul_left _ hp <;> rw [Int.mul_left_comm P 2] <;> omega

theorem Conditions.diagonal_of_grad (h : Conditions A U V k q ℓ W e r L)
    (ht : t ≤ N) (pn : 0 < N) (hw : 10^40 ≤ W) (ha : a ∈ U++V) (hb : b ∈ U++V) (hab : a ≠ b)
    (grad : ∀ i ∈ U++V, ∀ j ∈ U++V, i ≠ j →
      bounded (10^35*(per (meanPath A U V N t):Int)*radius U V e r i j)
        ((N:Int)*U.length*per A*gradient (meanPath A U V N t) b (dir A i j))) :
    let B := meanPath A U V N t
    (per B:Int) ≤ 2*H B a b (row B a) (row B a) ∧
      H B a b (row B a) (row B a) ≤ 2*(per B:Int) := by
  intro B
  let c := (N:Int)*U.length
  let F := fun x => c*per A*gradient B b x
  have p : 0 < c := Int.mul_pos (by omega) (by have := h.groups.left_size; have := h.size; omega)
  have zero : F (fun _ => 0) = 0 := by
    unfold F gradient
    generalize List.finRange n = l
    induction l <;> simp_all only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
      Int.zero_mul,Int.add_zero,Int.zero_add,Int.mul_zero]
  have add (x y) : F (fun i => x i + y i) = F x + F y := by
    unfold F gradient
    rw [← Int.mul_add]
    congr 1
    generalize List.finRange n = l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [Int.add_mul] at ih
      simp only [List.map_cons,List.sum_cons,Int.add_mul,ih]
      omega
  let K := 10^35*(per B:Int)*r
  have kn := Int.mul_nonneg (show (0:Int) ≤ 10^35 by decide) (Int.ofNat_nonneg (per B))
  have g (i) (hi : i ∈ U++V) (j) (hj : j ∈ U++V) (ij : i ≠ j) :
      bounded K (F (dir A i j)) := by
    rw [bounded_iff]
    apply Int.le_trans ((bounded_iff _ _).mp (grad i hi j hj ij))
    apply Int.mul_le_mul_of_nonneg_left _ kn
    unfold radius
    split
    · exact h.er
    · exact Int.le_refl _
  have z := mean_path_bound F zero add A U V N t h.groups.distinct
    (h.groups.left_size.trans h.groups.right_size.symm) ht
    K (Int.mul_nonneg kn (Int.le_of_lt h.pr)) g a ha b hb
  change bounded (c*K) (c*per A*gradient B b (dir B a b)) at z
  rw [grad_diff B a b hab] at z
  apply diag_bound c _ _ _ K p (Int.ofNat_pos.mpr h.hp) _ z
  have cap := Int.le_trans (Int.mul_le_mul_of_nonneg_right
    (show 2*10^35 ≤ (W:Int) by omega) (Int.le_of_lt h.pr)) h.width
  rw [show 2*K = (2*10^35*r)*(per B:Int) by unfold K; ac_rfl]
  exact Int.mul_le_mul_of_nonneg_right cap (Int.ofNat_nonneg _)

theorem Conditions.diagonal (h : Conditions A U V k q ℓ W e r L)
    (drift : Drift A (meanPath A U V N t) U V e r T ((N:Int)*U.length))
    (hT : 1000 ≤ T) (ht : t ≤ N) (pn : 0 < N) (hw : 10^40 ≤ W)
    (ha : a ∈ U++V) (hb : b ∈ U++V) (hab : a ≠ b) :
    let B := meanPath A U V N t
    (per B:Int) ≤ 2*H B a b (row B a) (row B a) ∧
      H B a b (row B a) (row B a) ≤ 2*(per B:Int) := by
  have p : 0 < (N:Int)*U.length :=
    Int.mul_pos (by omega) (by have := h.groups.left_size; have := h.size; omega)
  exact h.diagonal_of_grad ht pn hw ha hb hab
    (fun _ hi _ hj _ => h.grad_bound drift hT p hb hi hj)
end Minc.Path
