import PathStage
import TriAlgebra
set_option exponentiation.threshold 1000
set_option maxRecDepth 4096
namespace Minc.Path.Stage
open Grid Kernel
variable {n k q ℓ W N t : Nat} {A B : Matrix n} {U V : List (Fin n)}
    {e r T L c : Int} {a b : Fin n}

theorem replace (s : Stage A B U V k q ℓ W N t e r T L c)
    (ha : a ∈ U++V) (hb : b ∈ U++V) (F : (Fin n → Int) → Int)
    (add : ∀ x y, F (fun i => x i + y i) = F x + F y) (M : Int) (pm : 0 ≤ M)
    (bound : ∀ i ∈ U++V, ∀ j ∈ U++V, i ≠ j →
      bounded (10^240*M*radius U V e r i j) (c*per A*F (dir A i j))) :
    bounded M (10*(F (row B a)-F (row B b))) := by
  let G := fun x => c*per A*F x
  have hzero : F (fun _ => 0) = 0 := by
    have z := add (fun _ => 0) (fun _ => 0)
    simp only [Int.zero_add] at z
    omega
  have zero : G (fun _ => 0) = 0 := by simp [G,hzero]
  have plus (x y) : G (fun i => x i + y i) = G x + G y := by unfold G; rw [add,Int.mul_add]
  let K := 10^240*M*r
  have kn := Int.mul_nonneg (show (0:Int) ≤ 10^240 by decide) pm
  have g (i) (hi : i ∈ U++V) (j) (hj : j ∈ U++V) (ij : i ≠ j) :
      bounded K (G (dir A i j)) := by
    rw [bounded_iff]
    apply Int.le_trans ((bounded_iff _ _).mp (bound i hi j hj ij))
    apply Int.mul_le_mul_of_nonneg_left _ kn
    unfold radius
    split
    · exact s.cond.er
    · exact Int.le_refl _
  have z := mean_path_bound G zero plus A U V N t s.cond.groups.distinct
    (s.cond.groups.left_size.trans s.cond.groups.right_size.symm) s.time
    K (Int.mul_nonneg kn (Int.le_of_lt s.cond.pr)) g a ha b hb
  rw [← s.table, ← s.denom] at z
  have diff : F (dir B a b) = F (row B a) - F (row B b) := by
    have d := add (dir B a b) (row B b)
    simp only [dir,Schur.diff,Int.one_mul,Int.sub_add_cancel] at d ⊢
    rw [d, Int.add_sub_cancel]
  unfold G at z
  rw [diff, Int.mul_assoc c (per A:Int),bounded_scaled_iff _ _ _ (Int.le_of_lt s.pc)] at z
  have zv := (bounded_iff _ _).mpr (Int.le_of_mul_le_mul_left z s.pc)
  have caps : 10*K ≤ (per A:Int)*M := by
    have h := Int.le_trans (Int.mul_le_mul_of_nonneg_right (show (10:Int)*10^240 ≤ (W:Int) by have := s.width; omega) (Int.le_of_lt s.cond.pr)) s.cond.width
    rw [show 10*K = 10*10^240*r*M by unfold K; ac_rfl]
    exact Int.mul_le_mul_of_nonneg_right h pm
  have hp := Int.ofNat_pos.mpr s.cond.hp
  unfold bounded at zv ⊢
  constructor <;> apply Int.le_of_mul_le_mul_left _ hp <;>
    simp only [Int.mul_neg, Int.mul_left_comm (per A:Int) 10] <;> omega
end Minc.Path.Stage
