import TriPolarBound
import TriScaled
import GridBound

namespace Minc.Path
open Stable Grid
set_option maxHeartbeats 1000000

private theorem polar {V : Type} [Add V] [Sub V] (F : Cubic.Form V)
    (y : V) (x : Fin 3 → V) (a b B : Int)
    (h : ∀ i, bounded a (F.L y y (x i)))
    (g : ∀ i j, bounded b (F.L y (x i) (x j)))
    (diag : ∀ z, bounded (3*a) (F.L y y z) → bounded (9*b) (F.L y z z) →
        bounded B (F.L z z z)) :
    bounded B (6*F.L (x 0) (x 1) (x 2)) := by
  have a0 := h 0
  have a1 := h 1
  have a2 := h 2
  have b00 := g 0 0
  have b01 := g 0 1
  have b02 := g 0 2
  have b10 := g 1 0
  have b11 := g 1 1
  have b12 := g 1 2
  have b20 := g 2 0
  have b21 := g 2 1
  have b22 := g 2 2
  apply Cubic.polar_bound F
  all_goals
    apply diag
    all_goals
      simp only [Cubic.add₂,Cubic.sub₂,Cubic.add₃,Cubic.sub₃,bounded] at *
      omega

private theorem scalar (P K E Y : Int) (hp : 0<P) (hk : 0<K) (he : 0<E)
    (lo : P ≤ 2*Y) (hi : Y ≤ 2*P) :
    3*(K*P*E) ≤ Y*(100*K*E) ∧ 9*(K*P*E*E) ≤ Y*(100*K*E)^2 ∧
    1000*Y*(100*K*E)^3 ≤ 10^12*K^3*P*E^3 := by
  have l := Int.mul_le_mul_of_nonneg_right lo (Int.le_of_lt hk)
  rw [Int.mul_assoc 2] at l
  have a := Int.mul_pos (show 0<Y by omega) hk
  have b := Int.mul_le_mul_of_nonneg_left (show 1≤K by omega) (Int.le_of_lt a)
  rw [Int.mul_one] at b
  constructor
  · rw [show 3*(K*P*E)=3*(P*K)*E by ac_rfl,show Y*(100*K*E)=100*(Y*K)*E by ac_rfl]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt he)
  constructor
  · rw [show 9*(K*P*E*E)=9*(P*K)*(E*E) by ac_rfl,
        show Y*(100*K*E)^2=10000*(Y*K*K)*(E*E) by
          rw [show (10000:Int)=100*100 by decide]
          simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt (Int.mul_pos he he))
  rw [show 1000*Y*(100*K*E)^3 = (1000*100*100*100*Y)*(K^3*E^3) by
        simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl,
      show 10^12*K^3*P*E^3 = (10^12*P)*(K^3*E^3) by ac_rfl]
  exact Int.mul_le_mul_of_nonneg_right (by omega)
    (Int.le_of_lt (Int.mul_pos (Int.pow_pos hk) (Int.pow_pos he)))

private theorem mulBound {a b c : Int} (h : bounded a b) (hc : 0<c) :
    bounded (c*a) (c*b) := by
  have := Int.mul_le_mul_of_nonneg_left h.1 (Int.le_of_lt hc)
  rw [Int.mul_neg] at this
  exact ⟨this,Int.mul_le_mul_of_nonneg_left h.2 (Int.le_of_lt hc)⟩

variable {n : Nat}
theorem tri_mixed (A : Matrix n) (rs cs : List (Fin n)) (hc : cs.Nodup)
    (len : cs.length = rs.length + 3) (fresh : Fin n) (hfr : fresh ∉ rs)
    (y : Fin n → Int) (hy : ∀ i, 0 ≤ y i) (P c K : Int)
    (x : Fin 3 → Fin n → Int) (e : Fin 3 → Int)
    (hp : 0<P) (_pc : 0<c) (hk : 0<K) (he : ∀ i, 0<e i)
    (lo : P ≤ 2*tri A rs cs y y y) (hi : tri A rs cs y y y ≤ 2*P)
    (h : ∀ i, bounded (K*P*e i) (c*tri A rs cs y y (x i)))
    (g : ∀ i j, bounded (K*P*e i*e j) (c*c*tri A rs cs y (x i) (x j))) :
    bounded (10^12*K^3*P*e 0*e 1*e 2) (c^3*tri A rs cs (x 0) (x 1) (x 2)) := by
  let E := e 0*e 1*e 2
  let w := fun i : Fin 3 => e (i+1)*e (i+2)
  let z := fun i j => (w i*c)*x i j
  have pe : 0<E := Int.mul_pos (Int.mul_pos (he _) (he _)) (he _)
  have pw (i) : 0<w i := Int.mul_pos (he _) (he _)
  have eq (i) : w i*e i = E := by
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl
    · change e 1*e 2*e 0 = e 0*e 1*e 2; ac_rfl
    · change e 2*e 0*e 1 = e 0*e 1*e 2; ac_rfl
    · change e 0*e 1*e 2 = e 0*e 1*e 2; rfl
  have h1 (i) : bounded (K*P*E) (tri A rs cs y y (z i)) := by
    unfold z
    rw [tri_scale₃ A rs cs _ _ _ _ hc,← eq i]
    simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using mulBound (h i) (pw i)
  have h2 (i j) : bounded (K*P*E*E) (tri A rs cs y (z i) (z j)) := by
    unfold z
    rw [tri_scale₂ A rs cs _ _ _ _ hc,tri_scale₃ A rs cs _ _ _ _ hc,
      show K*P*E*E = K*P*(w i*e i)*(w j*e j) by rw [eq,eq]]
    simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using
      mulBound (g i j) (Int.mul_pos (pw i) (pw j))
  obtain ⟨l,m,u⟩ := scalar P K E _ hp hk pe lo hi
  have diag (v) (a : bounded (3*(K*P*E)) (tri A rs cs y y v))
      (b : bounded (9*(K*P*E*E)) (tri A rs cs y v v)) :
      bounded (10^12*K^3*P*E^3) (tri A rs cs v v v) := by
    unfold bounded at *
    have d := cubic_diagonal A rs cs hc len fresh hfr y v hy (100*K*E)
      (by omega) (Int.mul_pos (Int.mul_pos (by decide) hk) pe)
      (by rw [Int.neg_mul]; omega) (by rw [Int.neg_mul]; omega)
    rw [Int.neg_mul,Int.neg_mul] at d
    omega
  have f : bounded (10^12*K^3*P*E^3) (6*tri A rs cs (z 0) (z 1) (z 2)) :=
    polar (tri_as_form A rs cs hc) y z _ _ _ h1 h2 diag
  unfold z at f
  rw [tri_homogeneous A rs cs _ _ _ _ _ _ hc] at f
  have wprod : w 0*w 1*w 2=E*E := by
    change e 1*e 2*(e 2*e 0)*(e 0*e 1)=E*E
    unfold E; ac_rfl
  rw [show 10^12*K^3*P*E^3=E*E*(10^12*K^3*P*e 0*e 1*e 2) by
       rw [Int.pow_succ E,Int.pow_succ E,Int.pow_succ E,Int.pow_zero,Int.one_mul]
       unfold E; ac_rfl,
      show w 0*c*(w 1*c)*(w 2*c) = E*E*c^3 by
        rw [← wprod]; simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl,
      Int.mul_assoc (E*E)] at f
  unfold bounded at *
  constructor <;> apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pe pe)
  · rw [Int.mul_neg]; omega
  · omega

end Minc.Path
