import MixedDirection
import MoveFront
import TriAlgebra

namespace Minc.Stable
set_option maxHeartbeats 2400000

local macro "norm_tri" : tactic => `(tactic|
  (simp only [show (3:Int)=1+1+1 by decide,show (2:Int)=1+1 by decide,
     Int.pow_succ,Int.pow_zero,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero,
     Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.neg_mul,Int.mul_neg,
     Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega))

private theorem quartic_lag (t r b : Int) (ht : 0 ≤ t)
    (w : ∀ p q : Int, 0 < q → 0 ≤ p^4 - 2*r*p*q^3 + 3*t*t*q^4) :
    b*r ≤ t*(t+b*b) := by
  by_cases zero : t = 0
  · subst t
    have h := w 1 1 (by decide)
    have h' := w (-1) 1 (by decide)
    simp only [Int.pow_succ,Int.pow_zero,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero,
      Int.mul_neg,Int.neg_mul,Int.neg_neg] at h h'
    rw [show r = 0 by omega,Int.mul_zero,Int.zero_mul]
    exact Int.le_refl _
  let q := t+b*b
  let p := 2*t*b
  have hp : 0 < t := by omega
  have sq (x : Int) : 0 ≤ x*x := by by_cases hh : 0 ≤ x; exact Int.mul_nonneg hh hh; simpa only [Int.neg_mul_neg] using Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
  have hq : 0 < q := Int.add_pos_of_pos_of_nonneg hp (sq b)
  have bound : p*p ≤ t*q*q := by
    have e : t*q*q-p*p = t*((t-b*b)*(t-b*b)) := by unfold p q; norm_tri
    exact Int.le_of_sub_nonneg (e.symm ▸ Int.mul_nonneg ht (sq (t-b*b)))
  have upper : p^4 ≤ t*t*q^4 := by
    calc
      _ = (p*p)*(p*p) := by norm_tri
      _ ≤ (t*q*q)*(t*q*q) := Int.mul_self_le_mul_self (sq p) bound
      _ = _ := by norm_tri
  have h := w p q hq
  rw [Int.mul_assoc 3, Int.mul_assoc 3] at h
  have h' : 2*r*p*q^3 ≤ 4*(t*t*q^4) := by omega
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.mul_pos (show (0:Int)<4 by decide) hp)
    (show 0 < q^3 from Int.pow_pos hq))
  calc
    _ = 2*r*p*q^3 := by unfold p; rw [show (4:Int)=2*2 by decide]; ac_rfl
    _ ≤ _ := h'
    _ = 4*t*q^3*(t*q) := by rw [Int.pow_succ q 3]; ac_rfl

private theorem centered_lag (a t r b : Int) (ha : 0 < a) (ht : 0 ≤ t)
    (sign : ∀ X : GI, 0 < X.im → ∀ Y : Int, 0 < Y →
      GI.cross (quadGI a (-(-(a*t))) X (GI.real Y))
        (cubicGI a 0 (-(a*t)) (a*r) X (GI.real Y)) ≤ 0) :
    b*r ≤ t*(t+b*b) := by
  apply quartic_lag _ _ _ ht
  intro p q hq
  have w := wronskian _ _ _ _ _ _ sign p q hq
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos ha ha)
  rw [Int.mul_zero]
  apply Int.le_trans w
  norm_tri

variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

private theorem tri_shift (hc : cs.Nodup) (y x : Fin n → Int) :
    let T := tri A rs cs
    let a := T y y y
    let b := T y y x
    let c := T y x x
    let d := T x x x
    let z := fun i => a*x i-b*y i
    T y y z = 0 ∧ T y z z = -(a*(b*b-a*c)) ∧
      T z z z = a*(a*a*d-3*a*b*c+2*b*b*b) := by
  intro T a b c d z
  have lin (w v) : T z w v = a*T x w v - b*T y w v := by
    unfold z T
    rw [tri_sub,tri_scale,tri_scale]
  have mid (w v) : T w z v = a*T w x v - b*T w y v := by
    unfold T at lin ⊢
    rw [tri_flip A rs cs w z v hc,lin,tri_flip A rs cs x w v hc,tri_flip A rs cs y w v hc]
  have last (w v) : T w v z = a*T w v x - b*T w v y := by
    unfold T at lin ⊢
    rw [tri_rot A rs cs w v z hc,lin,← tri_rot A rs cs w v x hc,← tri_rot A rs cs w v y hc]
  have e1 : T x y y = b := (tri_rot A rs cs y y x hc).symm
  have e2 : T y x y = b := tri_swap A rs cs y x y
  have e3 : T x y x = c := tri_flip A rs cs x y x hc
  have e4 : T x x y = c := tri_rot A rs cs x x y hc
  simp only [lin,mid,last,e1,e2,e3,e4]
  unfold a b c d
  norm_tri

private theorem unshift_lag (a b c d : Int) (ha : 0 < a)
    (h : b*(a*a*d-3*a*b*c+2*b*b*b) ≤ (b*b-a*c)*(b*b-a*c+b*b)) :
    b*d ≤ c*c := by
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos ha ha)
  apply Int.le_of_sub_nonneg
  rw [show a*a*(c*c)-a*a*(b*d) =
    (b*b-a*c)*(b*b-a*c+b*b)-b*(a*a*d-3*a*b*c+2*b*b*b) by norm_tri]
  exact Int.sub_nonneg_of_le h

theorem tri_laguerre (hc : cs.Nodup) (len : cs.length = rs.length + 3)
    (r : Fin n) (hr : r ∉ rs) (y x : Fin n → Int) (hy : ∀ j, 0 ≤ y j)
    (ha : 0 < tri A rs cs y y y) :
    let T := tri A rs cs
    T y y y * T y x x ≤ T y y x * T y y x ∧
    T y y x * T x x x ≤ T y x x * T y x x := by
  intro T
  let B : Matrix n := fun i => if i = r then fun j => (y j).toNat else A i
  have same (i) (hi : i ∈ rs) : B i = A i := by
    have h : i ≠ r := fun e => hr (e ▸ hi)
    simp [B,h]
  have eq (v w z : Fin n → Int) : tri B rs cs v w z = T v w z := by
    simp only [T,tri_form,Hessian.replace_matrix A B rs _ same]
  have er : (fun j => (B r j : Int)) = y := by
    funext j
    simp [B,Int.toNat_of_nonneg (hy j)]
  have ek (v w : Fin n → Int) : Hessian.form B (r::rs) cs v w = T y v w := by
    rw [← tri_contract B rs cs r v w hc,er,eq]
  have len' : cs.length = (r::rs).length + 2 := by simp [len]
  have first := Hessian.reverse B (r::rs) cs hc len' y x (by rw [ek]; exact ha)
  simp only [ek] at first
  refine ⟨first,unshift_lag _ _ _ _ ha ?_⟩
  apply centered_lag _ _ _ _ ha (Int.sub_nonneg_of_le first)
  intro X hx Y _
  let z := fun i => T y y y*x i-T y y x*y i
  obtain ⟨hz,hzz,hzzz⟩ := tri_shift A rs cs hc y x
  have h := line_sign B rs cs hc (by omega) r y z (fun j _ => hy j) X hx Y
  dsimp only at h
  rw [quad_ortho B _ cs hc len' y z (by rw [ek]; exact hz),cubic_eval B rs cs hc len] at h
  simp only [eq,ek] at h
  change T y y z = 0 at hz
  change T y z z = _ at hzz
  change T z z z = _ at hzzz
  rw [hz,hzz,hzzz] at h
  exact h
end Minc.Stable
