import FourNorm
import SchurTriangle

namespace Minc.Kernel
open Stable Schur
variable {n : Nat} (A : Matrix n) (u s t v i : Fin n)

private theorem diff_orth (B : Form (Fin n)) (a z d : Vec (Fin n)) (S b : Int)
    (hz : B.K a z = 0) (hd : B.K a d = 0) : B.K a (diff S b z d) = 0 := by
  rw [B.symm, B.lin, B.symm z, B.symm d, hz, hd, Int.mul_zero, Int.mul_zero, Int.sub_zero]

/-- The component parallel to the reference row drops out in the Schur form. -/
theorem norm_diff_schur :
    let d := normRow A u s t v i - normRow A u s v t i
    schur A u s t i d d =
      gNum A u s t i * gNum A u s t i * schur A u s t i (row A v) (row A v) := by
  let B := form A u s t i
  let a := row A t
  let p := row A v
  let g := gNum A u s t i
  let h := gNum A u s v i
  let d := diff g h p a
  change M B a d d = g*g*M B a p p
  have h₁ : M B a a d = 0 := (M_symm B a a d).trans (Schur.kernel B a d)
  have h₂ : M B a p d = g*M B a p p := by
    rw [M_symm B a p d]
    unfold d
    rw [M_lin, M_symm B a a p, Schur.kernel, Int.mul_zero, Int.sub_zero]
  rw [show M B a d d = g*M B a p d - h*M B a a d from M_lin B a g h p a d,
    h₁, h₂, Int.mul_zero, Int.sub_zero, Int.mul_assoc]

theorem four_directions (hus : u ≠ s) (htu : t ≠ u) (hts : t ≠ s)
    (hvu : v ≠ u) (hvs : v ≠ s) (hvt : v ≠ t)
    (z : Fin n → Int) (R S : Int)
    (ht : 0 < gNum A u s t i) (hv : 0 < gNum A u s v i)
    (hz : four A u s t v i (row A v) (row A t) z = 0)
    (hS : S*S*schur A u s t i z z ≤
      gNum A u s t i * gNum A u s t i * (gNum A u s v i * gNum A u s v i))
    (hR : R*R*schur A u s t i (row A v) (row A v) ≤ gNum A u s v i * gNum A u s v i) :
    let d := normRow A u s t v i - normRow A u s v t i
    let y := fun j => S*z j
    let e := fun j => R*d j
    ∀ w, w = y ∨ w = y+e ∨ w = y-e →
      four A u s t v i (row A v) (row A t) w = 0 ∧
      schur A u s t i w w ≤ 4*(gNum A u s t i*gNum A u s t i)*(gNum A u s v i*gNum A u s v i) := by
  intro d y e w hw
  let B := form A u s t i
  let a := row A t
  let p := row A v
  let g := gNum A u s t i
  let h := gNum A u s v i
  rw [four_contract A u s t v i hvu hvs hvt] at hz ⊢
  have hd : B.K a d = 0 := by
    have hap : B.K a p = h := four_cross_g A u s t v i htu hts hvu hvs hvt
    have haa : B.K a a = g := rfl
    change B.K a (diff g h p a) = 0
    rw [B.symm, B.lin, B.symm p, hap, haa, Int.mul_comm, Int.sub_self]
  have hgg : 0 < g*g := Int.mul_pos ht ht
  have hhh : 0 < h*h := Int.mul_pos hv hv
  have bound : R*R*M B a d d ≤ g*g*(h*h) := by
    have hd' : M B a d d = g*g*M B a p p := norm_diff_schur A u s t v i
    rw [hd', Int.mul_left_comm (R*R) (g*g)]
    exact Int.mul_le_mul_of_nonneg_left hR (Int.le_of_lt hgg)
  have hz' : S*S*M B a z z ≤ g*g*(h*h) := hS
  have all (b : Int) (hb : b*b*M B a d d ≤ g*g*(h*h)) :
      B.K a (diff S b z d) = 0 ∧ M B a (diff S b z d) (diff S b z d) ≤ 4*(g*g)*(h*h) := by
    refine ⟨diff_orth B a z d S b hz hd, ?_⟩
    have tr := triangle B a (schur_psd A u s t i hus htu hts ht) S b z d
    rw [Int.mul_assoc 4]
    omega
  change B.K a w = 0 ∧ M B a w w ≤ 4*(g*g)*(h*h)
  rcases hw with rfl | rfl | rfl
  · have ey : y = diff S 0 z d := by funext j; simp [y, diff]
    rw [ey]
    apply all
    rw [Int.zero_mul, Int.zero_mul]
    exact Int.le_of_lt (Int.mul_pos hgg hhh)
  · have ep : y+e = diff S (-R) z d := by
      funext j
      change S*z j + R*d j = S*z j - (-R)*d j
      rw [Int.neg_mul, Int.sub_neg]
    rw [ep]
    apply all
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    exact bound
  · exact all R bound

end Minc.Kernel
