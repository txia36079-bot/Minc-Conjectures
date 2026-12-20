import Std

namespace Minc
namespace WeightCompare

private def Near (P m n x y : Int) : Prop :=
  -(n*m*y) ≤ P*(x-y) ∧ P*(x-y) ≤ n*m*y

private theorem scale {P m n x y : Int} (h : Near P m n x y) (z : Int) (hz : 0 ≤ z) :
    Near P m n (x*z) (y*z) := by
  have a := Int.mul_le_mul_of_nonneg_right h.1 hz
  have b := Int.mul_le_mul_of_nonneg_right h.2 hz
  rw [Int.neg_mul,Int.mul_assoc (n*m), Int.mul_assoc P, Int.sub_mul] at a
  rw [Int.mul_assoc (n*m), Int.mul_assoc P, Int.sub_mul] at b
  exact ⟨a,b⟩

private theorem chain {P m n r x y z : Int} (hp : 0 < P) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hr : r ≤ 100000) (hz : 0 ≤ z) (width : 100000*m ≤ P)
    (a : Near P m n x y) (b : Near P m r y z) :
    Near P m (2*n+r) x z := by
  have rm := Int.le_trans (Int.mul_le_mul_of_nonneg_right hr hm) width
  have rz := Int.mul_le_mul_of_nonneg_right rm hz
  unfold Near at *
  rw [Int.mul_sub] at a b ⊢
  have yz : y ≤ 2*z := by
    apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_left_comm P 2]
    omega
  have l := Int.mul_le_mul_of_nonneg_left yz (Int.mul_nonneg hn hm)
  rw [Int.mul_left_comm (n*m) 2] at l
  rw [Int.add_mul,Int.add_mul,Int.mul_assoc 2,Int.mul_assoc 2]
  omega

private theorem reverse201 {P m x y : Int} (hp : 0 < P) (hm : 0 ≤ m)
    (hy : 0 ≤ y) (width : 100000*m ≤ P) (h : Near P m 201 x y) :
    Near P m 402 y x := by
  have t := Int.mul_le_mul_of_nonneg_right (show 402*m ≤ P by omega) hy
  unfold Near at *
  rw [Int.mul_sub] at h ⊢
  rw [Int.mul_assoc 402] at t
  rw [Int.mul_assoc 201] at h
  have le : y ≤ 2*x := by
    apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_left_comm P 2]
    omega
  have aux := Int.mul_le_mul_of_nonneg_left le hm
  rw [Int.mul_left_comm m 2] at aux
  rw [Int.mul_assoc 402]
  omega

end WeightCompare
open WeightCompare

theorem weight_compare (P k c d U W D b m : Int)
    (hp : 0 < P) (hk : 0 < k) (hc : 0 < c) (hd : 0 < d)
    (hu : 0 < U) (hw : 0 < W) (hD : 0 < D) (hb : 0 < b) (hm : 0 ≤ m)
    (width : 100000*m ≤ P)
    (hW : -(201*m*k*D) ≤ P*(W*c-k*D) ∧ P*(W*c-k*D) ≤ 201*m*k*D)
    (hB : -(200*m*D) ≤ P*(b*c-D) ∧ P*(b*c-D) ≤ 200*m*D)
    (hU : -(20*m*U*c) ≤ P*(d*D*W-U*c) ∧ P*(d*D*W-U*c) ≤ 20*m*U*c)
    (hC : -m ≤ k*c-P ∧ k*c-P ≤ m) (hdP : -m ≤ d-P ∧ d-P ≤ m) :
    -(10000*m*U) ≤ P*(k*k*c*b*b-U) ∧ P*(k*k*c*b*b-U) ≤ 10000*m*U := by
  have d0 := Int.le_of_lt hd
  have c0 := Int.le_of_lt hc
  have D0 := Int.le_of_lt hD
  have kD := Int.le_of_lt (Int.mul_pos hk hD)
  have u0 := Int.le_of_lt hu
  have a : Near P m 200 (b*c) D := hB
  have a₁ := scale a (b*c) (Int.le_of_lt (Int.mul_pos hb hc))
  have a₂ := scale a D D0
  rw [Int.mul_comm (b*c) D] at a₂
  have a₃ := chain hp hm (by decide) (by decide) (Int.mul_nonneg D0 D0) width a₁ a₂
  have first := scale a₃ (k*k*c) (Int.le_of_lt (Int.mul_pos (Int.mul_pos hk hk) hc))
  have near_d : Near P m 4 (k*c) d := by
    have l := Int.mul_le_mul_of_nonneg_left (show -(2*m) ≤ k*c-d by omega) (Int.le_of_lt hp)
    have r := Int.mul_le_mul_of_nonneg_left (show k*c-d ≤ 2*m by omega) (Int.le_of_lt hp)
    have v := Int.mul_le_mul_of_nonneg_right (show P ≤ 2*d by omega) hm
    rw [Int.mul_neg, Int.mul_left_comm P 2] at l
    rw [Int.mul_left_comm P 2] at r
    rw [Int.mul_assoc 2] at v
    unfold Near
    rw [Int.mul_assoc 4, Int.mul_comm m d]
    omega
  have second := scale near_d (D*(k*D)) (Int.mul_nonneg D0 kD)
  rw [show D*D*(k*k*c) = k*c*(D*(k*D)) by ac_rfl] at first
  have h₁ := chain hp hm (by decide) (by decide)
    (Int.mul_nonneg d0 (Int.mul_nonneg D0 kD)) width first second
  rw [Int.mul_assoc (201*m) k D] at hW
  have third := scale (reverse201 hp hm kD width hW) (d*D) (Int.mul_nonneg d0 D0)
  rw [show k*D*(d*D) = d*(D*(k*D)) by ac_rfl] at third
  have h₂ := chain hp hm (by decide) (by decide)
    (Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hw hc)) (Int.mul_nonneg d0 D0)) width h₁ third
  rw [Int.mul_assoc (20*m) U c] at hU
  have fourth := scale (show Near P m 20 (d*D*W) (U*c) from hU) c c0
  rw [show W*c*(d*D) = d*D*W*c by ac_rfl] at h₂
  have h₃ := chain hp hm (by decide) (by decide)
    (Int.mul_nonneg (Int.mul_nonneg u0 c0) c0) width h₂ fourth
  have h₄ : Near P m 5640 ((k*k*c*b*b)*(c*c)) (U*(c*c)) := by
    rw [show k*k*c*b*b*(c*c) = b*c*(b*c)*(k*k*c) by ac_rfl, ← Int.mul_assoc U]
    exact h₃
  unfold Near at h₄
  rw [← Int.sub_mul, ← Int.mul_assoc P, ← Int.mul_assoc (5640*m) U, ← Int.neg_mul] at h₄
  have l := Int.le_of_mul_le_mul_right h₄.1 (Int.mul_pos hc hc)
  have r := Int.le_of_mul_le_mul_right h₄.2 (Int.mul_pos hc hc)
  rw [Int.mul_assoc 5640] at l r
  rw [Int.mul_assoc 10000]
  have := Int.mul_nonneg hm u0
  omega

end Minc
