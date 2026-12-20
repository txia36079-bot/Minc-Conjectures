import TwoPoint
import EndGradient
import EndSum
import EndGap
import PooledEnd
namespace Minc
open Grid Path
set_option exponentiation.threshold 1000
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem endpoint_of_two_point {W : Nat} (hw : 10^500 ≤ W) (drop : TwoPointDrop) :
    EndpointDrop W := by
  intro R hr
  obtain ⟨M,hm,main⟩ := drop (8*R) (by omega)
  let T := 10^85*R
  have ht : 1000 ≤ T := by unfold T; omega
  refine ⟨M,T,hm,ht,?_⟩
  intro n k q ℓ A U V a b e r L h tl _ _ cap ha hb lo _ gap drift
  let B := meanPath A U V 1 1
  let Q := (U.length:Int)^n
  have pu : 0 < (U.length:Int) := by have := h.groups.left_size; have := h.size; omega
  have pq : 0 < Q := Int.pow_pos pu
  have t0 : 1000 ≤ (T:Int) := by omega
  have t1 : 10^85*(R:Int) ≤ (T:Int) := by
    unfold T
    rw [Int.natCast_mul,Int.natCast_pow]
    exact Int.le_refl _
  have mass := h.box_mass drift t0 pu
  obtain ⟨pd,wd,md⟩ := two_point_size M (per A) Q ℓ r (per B)
    (Int.ofNat_nonneg _) (Int.ofNat_nonneg _) h.pr pq h.cap lo mass.1 mass.2
  have d := drift .mass trivial
  change bounded ((per A:Int)*Q) ((T:Int)*((per B:Int)-Q*per A)) at d
  rw [Int.mul_comm (per A:Int) Q] at d
  have g := h.end_gradient hw t0 tl drift rfl ha hb
  have z := end_sum h hw t0 tl rfl drift ha hb
  have band := h.groups.across a ha b hb
  rw [gap_difference] at gap
  have changeSum (x y p : Int) : x+y-2*p = (x-p)+(y-p) := by omega
  rw [changeSum,changeSum] at z
  obtain ⟨newgap,b₁,b₂⟩ := end_gap (per A) R Q T r (per B)
    ((overlapNum B b a:Int)-per B) ((overlapNum B a b:Int)-per B)
    ((overlapNum A b a:Int)-per A) ((overlapNum A a b:Int)-per A)
    (Int.ofNat_pos.mpr h.hp) (Int.ofNat_pos.mpr hr) pq h.pr t1 band.2 band.1 gap d g.1 g.2 z
  have size := Nat.le_trans (Nat.mul_le_mul_right ℓ (show 4 ≤ T by omega)) cap
  apply h.pooled_drop (B := B) rfl t0 drift size
  apply main (B := B) h.groups.distinct h.groups.left_size h.groups.right_size ha hb
    (fun _ hi => h.end_rows rfl (.inl rfl) hi ha)
    (fun _ hi => h.end_rows rfl (.inr rfl) hi hb) pd wd b₂ b₁ _ md
  rw [gap_difference,Int.natCast_mul]
  have p := Int.mul_le_mul_of_nonneg_left newgap (show (0:Int) ≤ 2*2 by decide)
  rw [show ((8:Nat):Int) = 2*2*2 by decide]
  simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using p

theorem of_two_point (drop : TwoPointDrop) : SparseDescent ∧ LargeDegree :=
  of_endpoint (W := 10^500) (Nat.le_refl _) (endpoint_of_two_point (Nat.le_refl _) drop)
end Minc
