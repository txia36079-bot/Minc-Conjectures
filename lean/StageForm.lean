import StageMass
import StageTri
import StageQuart

set_option exponentiation.threshold 1000
namespace Minc.Path.Stage
open Kernel Grid Stable

variable {n k q ℓ W N t : Nat} {A B : Matrix n} {U V X : List (Fin n)}
    {e r T L c K : Int} {a b u v : Fin n}

private theorem mean_first (F : (Fin n → Int) → Int)
    (add : ∀ x y, F (fun i => x i + y i) = F x + F y)
    {D R : Int} (hr : 0 ≤ R) (pc : 0 < c) (den : c = (N:Int)*X.length)
    (h : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → bounded R (c*D*F (dir A i j)))
    (i) (hi : i ∈ X) : bounded R (D*N*F (meanDelta A X i)) := by
  have z := add (fun _ => 0) (fun _ => 0)
  simp only [Int.add_zero] at z
  have zero : F (fun _ => 0) = 0 := by omega
  have b := mean_delta_bound (fun x => c*D*F x)
    (by simp only [zero,Int.mul_zero]) (by intro x y; simp only [add,Int.mul_add]) A X R hr h i hi
  have l := Int.mul_le_mul_of_nonneg_left b.1 (Int.ofNat_nonneg N)
  have g := Int.mul_le_mul_of_nonneg_left b.2 (Int.ofNat_nonneg N)
  rw [Int.mul_neg,← Int.mul_assoc (N:Int) _ R,← den] at l
  rw [← Int.mul_assoc (N:Int) _ R,← den] at g
  have eq : c*(D*N*F (meanDelta A X i)) = (N:Int)*(c*D*F (meanDelta A X i)) := by ac_rfl
  constructor <;> apply Int.le_of_mul_le_mul_left _ pc
  · rw [Int.mul_neg,eq]; exact l
  · rw [eq]; exact g

private theorem shrink {Z R Q Y x : Int} (pos : 0 < Z) (cap : Q ≤ Z*R)
    (eq : Y = Z*x) (h : bounded Q Y) : bounded R x := by
  rw [eq] at h
  constructor <;> apply Int.le_of_mul_le_mul_left _ pos
  · rw [Int.mul_neg]; exact Int.le_trans (Int.neg_le_neg cap) h.1
  · exact Int.le_trans h.2 cap

variable (s : Stage A B U V k q ℓ W N t e r T L c)
include s

private theorem cap_form (ab : a ≠ b) (hk : (10:Int)^330 ≤ K)
    (R : Int) (hr : 0 ≤ R) {M : Int} (hm : M ≤ 10^320) :
    M*(per B:Int)*R ≤ c*c*per A*(K*(R*c^(rest a b).length)) := by
  have len := two_length a b ab
  rw [show ((List.finRange n).erase a).erase b = rest a b from double_erase a b,
    List.length_finRange] at len
  have box := (s.cond.box_mass s.drift s.precision s.pc).2
  have q := Int.mul_pos (Int.ofNat_pos.mpr s.cond.hp) (Int.pow_pos (m:=n) s.pc)
  have h := Int.mul_le_mul_of_nonneg_right hk (Int.le_of_lt q)
  have l := Int.mul_le_mul_of_nonneg_right hm (Int.ofNat_nonneg (per B))
  have d : M*(per B:Int) ≤ K*((per A:Int)*c^n) := by omega
  have pow : c^n = c^(rest a b).length*c*c := by
    conv => lhs; rw [len,Int.pow_succ,Int.pow_succ]
  rw [pow] at d
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using Int.mul_le_mul_of_nonneg_right d hr

private theorem form_ref (side : X = U ∨ X = V)
    (ha : a ∈ U++V) (hb : b ∈ U++V) (hu : u ∈ U++V) (hv : v ∈ U++V)
    (ab : a ≠ b) (hk : (10:Int)^330 ≤ K) :
    let P := (per A:Int)
    let m := radius U V e r u v
    let R := m*m*c^(rest a b).length
    reference A B X ((K*R*e*e)/(P*P*P*N)) ((K*R*e)/(P*P*N)) (.form a b u v) := by
  intro P m R
  obtain ⟨sub,len,size,rad⟩ := s.group_data side
  have nd : X.Nodup := by
    obtain ⟨l,g,_⟩ := List.pairwise_append.mp s.cond.groups.distinct
    rcases side with rfl|rfl <;> assumption
  obtain ⟨j,hj,ja,jb⟩ := path_witness X nd size a b
  have hp : 0<P := Int.ofNat_pos.mpr s.cond.hp
  have pn : 0 < (N:Int) := by have := s.mesh; omega
  have pe := s.cond.positive
  have pm := s.pr u v
  have pp := Int.mul_pos hp hp
  have pk : 0<K := by omega
  have pos := Int.mul_pos (Int.mul_pos s.pc s.pc) hp
  have pr : 0 < K*R*e := Int.mul_pos (Int.mul_pos pk
    (Int.mul_pos (Int.mul_pos pm pm) (Int.pow_pos s.pc))) pe
  have den : c = (N:Int)*X.length := by rw [len,s.denom]
  refine ⟨j,hj,ja,jb,?_,?_⟩
  · intro i hi ij ia ib
    rw [s.dir_group side hj hi,quart_scale]
    apply error_floor (Int.mul_pos (Int.mul_pos pp hp) pn)
    apply mean_scaled (fourth B a b i j (dir A j i) (dir A u v) (dir A u v)) _ _
      (Int.le_of_lt (Int.mul_pos pr pe)) s.pc den (Int.ofNat_nonneg _) _ _ hi
    · have z := quart_scale₄ B (((rest a b).erase i).erase j) _ 0 (dir A j i)
        (dir A u v) (dir A u v) (dir A u v) (range_nd n)
      simpa [fourth] using z
    · intro x y; exact quart_add₄ _ _ _ _ _ _ _ _ (range_nd n)
    · rw [den,← Int.natCast_mul]; exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    · intro p h₁ z h₂ _
      have h := s.quart_bound ha hb ab (sub hi) ia ib (sub hj) ja jb ij.symm
        (sub hj) (sub hi) hu hv hu hv (sub h₁) (sub h₂)
      rw [rad _ hj _ hi,rad _ h₁ _ h₂] at h
      apply shrink pos _ _ h
      · have cap := s.cap_form ab hk (m*m*e*e)
          (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos pm pm) pe) pe))
          (Int.le_refl (10^320))
        unfold R m P at *
        simpa only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using cap
      · unfold P; simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl
  · intro i hi _
    apply error_floor (Int.mul_pos pp pn)
    apply mean_first (third B a b j (dir A u v) (dir A u v)) _ (Int.le_of_lt pr) s.pc den _ i hi
    · intro x y
      exact Cubic.add₃ (tri_as_form B ((rest a b).erase j) _ (range_nd n)) _ _ x y
    · intro p h₁ z h₂ _
      have h := s.tri_bound ha hb ab (sub hj) ja jb hu hv hu hv (sub h₁) (sub h₂)
      rw [rad _ h₁ _ h₂] at h
      apply shrink pos _ _ h
      · have cap := s.cap_form ab hk (m*m*e)
          (Int.le_of_lt (Int.mul_pos (Int.mul_pos pm pm) pe))
          (show (10:Int)^240 ≤ 10^320 by decide +kernel)
        unfold R m P at *
        simpa only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using cap
      · unfold P third; simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl

theorem form_error (ha : a ∈ U++V) (hb : b ∈ U++V) (hu : u ∈ U++V) (hv : v ∈ U++V)
    (ab : a ≠ b) (_uv : u ≠ v) (hk : (10:Int)^330 ≤ K) :
    let i := Index.form a b u v
    let R := scale A U V e r i * c^degree i
    let P := (per A:Int)
    let z := pathFactor A i
    ∃ E H : Int, 0 ≤ E ∧ 0 ≤ H ∧ P*P*z*N*E ≤ K*R*e*e ∧ P*z*N*H ≤ K*R*e ∧
      reference A B U E H i ∧ reference A B V E H i := by
  have hp := Int.ofNat_pos.mpr s.cond.hp
  have pn : 0 < (N:Int) := by have := s.mesh; omega
  have pe := s.cond.positive
  have pk : 0 < K := by omega
  have p := Int.mul_pos (Int.mul_pos (Int.mul_pos hp hp) hp) pn
  have q := Int.mul_pos (Int.mul_pos hp hp) pn
  have g := Int.mul_pos (Int.mul_pos pk (Int.mul_pos (Int.mul_pos (s.pr u v) (s.pr u v))
    (Int.pow_pos (m:=(rest a b).length) s.pc))) pe
  exact ⟨_,_,Int.ediv_nonneg (Int.le_of_lt (Int.mul_pos g pe)) (Int.le_of_lt p),
    Int.ediv_nonneg (Int.le_of_lt g) (Int.le_of_lt q),error_cap p,error_cap q,
    s.form_ref (.inl rfl) ha hb hu hv ab hk,s.form_ref (.inr rfl) ha hb hu hv ab hk⟩

end Minc.Path.Stage
