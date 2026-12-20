import StageMass
import StageTri
import TriAlgebra

namespace Minc.Path
open Grid Kernel Stable

theorem scaled_into {C R S x : Int} (p : 0 < C) (le : R ≤ C*S)
    (b : bounded R (C*x)) : bounded S x := by
  constructor <;> apply Int.le_of_mul_le_mul_left _ p
  · rw [Int.mul_neg]; exact Int.le_trans (Int.neg_le_neg le) b.1
  · exact Int.le_trans b.2 le

namespace Stage
variable {n k q ℓ W N t : Nat} {A B : Matrix n} {U V X : List (Fin n)}
    {e r T L c K : Int} {a u v : Fin n}
variable (s : Stage A B U V k q ℓ W N t e r T L c)
include s

theorem grad_ref (side : X = U ∨ X = V) (ha : a ∈ U++V)
    (hu : u ∈ U++V) (hv : v ∈ U++V) (hk : (10:Int)^250 ≤ K) :
    let R := radius U V e r u v * c^degree (.grad a u v)
    let P := (per A:Int)
    reference A B X (K*R*e*e/(P*P*1*N)) (K*R*e/(P*1*N)) (.grad a u v) := by
  intro R P
  obtain ⟨sub,len,size,rad⟩ := s.group_data side
  have nd : X.Nodup := by
    obtain ⟨d,g,_⟩ := List.pairwise_append.mp s.cond.groups.distinct
    rcases side with rfl|rfl <;> assumption
  obtain ⟨j,hj,ja,_⟩ := path_witness X nd size a a
  have pc := s.pc
  have hp : 0 < P := Int.ofNat_pos.mpr s.cond.hp
  have pn : 0 < (N:Int) := by have := s.mesh; omega
  have pe := s.cond.positive
  have den : c = (N:Int)*X.length := by rw [len,s.denom]
  let ρ := radius U V e r u v
  have pr : 0 < ρ := s.pr u v
  have le (k₀ : Int) (h : k₀ ≤ 10^240) :
      k₀*(per B:Int)*ρ*e ≤ c*P*(K*R*e) := by
    have m := (s.cond.box_mass s.drift s.precision pc).2
    have q := Int.mul_pos hp (Int.pow_pos (m:=n) pc)
    have z := Int.mul_le_mul_of_nonneg_right hk (Int.le_of_lt q)
    have l := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt s.pb)
    have g : k₀*(per B:Int) ≤ K*(P*c^n) := by unfold P at *; omega
    have eq : n = degree (.grad a u v) + 1 := by
      rw [degree,List.length_erase_of_mem (Laplace.member a),List.length_finRange]; omega
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right g
      (Int.le_of_lt pr)) (Int.le_of_lt pe))
    rw [show c^n = c^degree (.grad a u v)*c from
      (congrArg (fun m : Nat => c^m) eq).trans (Int.pow_succ _ _)]
    unfold R ρ
    apply (show ∀ a b : Int, a = b → a ≤ b by intro a b hab; omega); ac_rfl
  refine ⟨j,hj,ja,?_,?_⟩
  · intro i hi ne ia
    let F := tri B ((rest a i).erase j) (List.finRange n) (dir A j i) (dir A u v)
    let d := (((N-t)*X.length:Nat):Int)
    rw [s.dir_group side hj hi,tri_scale]
    apply error_floor (Int.mul_pos (Int.mul_pos (Int.mul_pos hp hp) (by decide)) pn)
    have le' : 10^240*(per B:Int)*e*ρ*e ≤ c*P*(K*R*e*e) := by
      have h := Int.mul_le_mul_of_nonneg_right (le _ (Int.le_refl _)) (Int.le_of_lt pe)
      rw [Int.mul_right_comm ((10:Int)^240*(per B:Int)) e ρ]
      rw [← Int.mul_assoc (c*P)]
      exact h
    apply scaled_into (Int.mul_pos pc hp) le'
    rw [← Int.mul_assoc,← Int.mul_assoc (c*P) (P*P*1)] 
    apply mean_scaled F _ _ (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos
      (Int.mul_pos (show (0:Int)<10^240 by decide +kernel) s.pb) pe) pr) pe)) pc den (Int.ofNat_nonneg _) _ _ hi
    · unfold F
      rw [tri_rot _ _ _ _ _ _ (range_nd n)]
      simpa using tri_scale B ((rest a i).erase j) (List.finRange n) 0
        (dir A j i) (dir A j i) (dir A u v)
    · intro x y
      unfold F
      rw [tri_rot _ _ _ _ _ _ (range_nd n),tri_add,
        ← tri_rot _ _ _ _ _ x (range_nd n),← tri_rot _ _ _ _ _ y (range_nd n)]
    · rw [den,← Int.natCast_mul]
      exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    · intro b hb l hl _
      have h := s.tri_bound ha (sub hi) ia.symm (sub hj) ja ne.symm (sub hj) (sub hi)
        hu hv (sub hb) (sub hl)
      rw [rad _ hj _ hi,rad _ hb _ hl] at h
      rw [show c*c*(c*P*(P*P*1)) = (c*P)^3 by
        simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_one]; ac_rfl]
      exact h
  · intro hx
    let F := background B a j
    let y := dir A u v
    apply error_floor (Int.mul_pos (Int.mul_pos hp (by decide)) pn)
    apply scaled_into (Int.mul_pos pc hp) (le (10^71) (by decide +kernel))
    rw [show c*P*(P*1*N*H B a j y (meanDelta A X a)) =
      P*P*N*(c*H B a j y (meanDelta A X a)) by rw [Int.mul_one]; ac_rfl]
    apply mean_scaled (F.K y) _ _ (Int.le_of_lt (Int.mul_pos (Int.mul_pos
      (Int.mul_pos (show (0:Int)<10^71 by decide) s.pb) pr) pe)) pc den (Int.le_of_lt pc) (Int.le_refl _) _ hx
    · have z := F.lin 0 0 y y y
      rw [F.symm,show (fun _ => (0:Int)) = Schur.diff 0 0 y y by funext l; simp [Schur.diff]]
      simpa using z
    · intro x z
      rw [F.symm _ (fun l => x l+z l),F.symm _ x,F.symm _ z,
        show (fun l => x l+z l) = Schur.diff 1 (-1) x z by funext l; simp [Schur.diff,Int.sub_neg]]
      simpa [Int.sub_neg] using F.lin 1 (-1) x z y
    · intro b hb l hl _
      have h := s.pair ha (sub hj) ja.symm hu hv (sub hb) (sub hl)
      rw [rad _ hb _ hl] at h
      rw [show c*c*(P*P) = c*P*(c*P) by ac_rfl]
      exact h

theorem grad_error (ha : a ∈ U++V) (hu : u ∈ U++V) (hv : v ∈ U++V)
    (_uv : u ≠ v) (hk : (10:Int)^250 ≤ K) :
    let i := Index.grad a u v
    let R := scale A U V e r i * c^degree i
    let P := (per A:Int)
    let z := pathFactor A i
    ∃ E H : Int, 0 ≤ E ∧ 0 ≤ H ∧ P*P*z*N*E ≤ K*R*e*e ∧ P*z*N*H ≤ K*R*e ∧
      reference A B U E H i ∧ reference A B V E H i := by
  have hp := Int.ofNat_pos.mpr s.cond.hp
  have pn : 0 < (N:Int) := by have := s.mesh; omega
  have pe := s.cond.positive
  have pk : 0 < K := by omega
  have p := Int.mul_pos (Int.mul_pos (Int.mul_pos hp hp) (show (0:Int)<1 by decide)) pn
  have q := Int.mul_pos (Int.mul_pos hp (show (0:Int)<1 by decide)) pn
  have g := Int.mul_pos (Int.mul_pos pk (Int.mul_pos (s.pr u v)
    (Int.pow_pos (m:=degree (.grad a u v)) s.pc))) pe
  exact ⟨_,_,Int.ediv_nonneg (Int.le_of_lt (Int.mul_pos g pe)) (Int.le_of_lt p),
    Int.ediv_nonneg (Int.le_of_lt g) (Int.le_of_lt q),error_cap p,error_cap q,
    s.grad_ref (.inl rfl) ha hu hv hk,s.grad_ref (.inr rfl) ha hu hv hk⟩
end Stage
end Minc.Path
