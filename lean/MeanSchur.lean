import WeightedRow
import FormSum
import BandBackground

namespace Minc.Kernel
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

private theorem sq_nn (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))

theorem cross_upper (Q C U V X Y Z : Int)
    (hq : 0 ≤ Q) (hc : 0 ≤ C) (hu : 0 ≤ U) (hv : 0 ≤ V) (hy : 0 ≤ Y)
    (ex : Q*X ≤ C*(U*U)) (ey : Q*Y ≤ C*(V*V)) (cs : Z*Z ≤ X*Y) :
    Q*Z ≤ C*(U*V) := by
  have e : Q*Z*(Q*Z) ≤ C*(U*V)*(C*(U*V)) := by
    calc
      _ = Q*Q*(Z*Z) := by ac_rfl
      _ ≤ Q*Q*(X*Y) := Int.mul_le_mul_of_nonneg_left cs (sq_nn Q)
      _ = Q*X*(Q*Y) := by ac_rfl
      _ ≤ C*(U*U)*(C*(V*V)) := Int.mul_le_mul ex ey
        (Int.mul_nonneg hq hy)
        (Int.mul_nonneg hc (sq_nn U))
      _ = _ := by ac_rfl
  have nn := Int.mul_nonneg hc (Int.mul_nonneg hu hv)
  apply Int.le_of_not_gt
  intro bad
  have e₁ := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt bad) nn
  have e₂ := Int.mul_lt_mul_of_pos_left bad (Int.lt_of_le_of_lt nn bad)
  omega

theorem weighted_le (xs : List (Fin n)) (w f g : Fin n → Int) (Q C : Int)
    (hw : ∀ t, 0 ≤ w t) (h : ∀ t ∈ xs, 0 < w t → Q*f t ≤ C*g t) :
    Q*Average.total xs (fun t => w t*f t) ≤ C*Average.total xs (fun t => w t*g t) := by
  induction xs with
  | nil => simp [Average.total]
  | cons t xs ih =>
    have e : w t * (Q*f t) ≤ w t * (C*g t) := by
      by_cases pos : 0 < w t
      · exact Int.mul_le_mul_of_nonneg_left (h t (by simp) pos) (hw t)
      have eq : w t = 0 := by have := hw t; omega
      simp [eq]
    rw [Int.mul_left_comm (w t) Q,Int.mul_left_comm (w t) C] at e
    simp only [Average.total,List.map_cons,List.sum_cons,Int.mul_add] at *
    exact Int.add_le_add e (ih (fun j hj => h j (by simp [hj])))

theorem mean_schur (i : Fin n) (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (b : Fin n → Int) :
    let x := meanNumerator A u s i b
    (per A : Int)*per A*Schur.M (background A u s) (row A s) x x ≤
      400*(m*m)*(H A u s (row A s) x * H A u s (row A s) x) := by
  intro x
  let w := fun t => (A t i : Int)*b t*b t
  let B := background A u s
  let a := row A s
  let Q := (per A : Int)*per A
  let C := 400*(m*m)
  let U := fun t => B.K a (row A t)
  have hw (t : Fin n) : 0 ≤ w t := by
    unfold w
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (Int.ofNat_nonneg _) (sq_nn _)
  have band (t : Fin n) (ht : t ∈ rest u s) (p : 0 < w t) : BandTriple A k m u s t := by
    apply bands t ht
    apply Nat.pos_of_ne_zero
    intro e
    simp [w,e] at p
  have hu (t : Fin n) (ht : t ∈ rest u s) (pt : 0 < w t) : 0 ≤ U t := by
    change 0 ≤ H A u s (row A s) (row A t)
    rw [(band t ht pt).overlap_H]
    exact Int.ofNat_nonneg _
  have pair (t : Fin n) (ht : t ∈ rest u s) (pt : 0 < w t) (v : Fin n) (hv : v ∈ rest u s) (pv : 0 < w v) :
      Q * Schur.M B a (row A t) (row A v) ≤ C * (U t * U v) := by
    have ps := (band t ht pt).background_psd hm hk budget
    exact cross_upper Q C _ _ _ _ _ (sq_nn _) (Int.mul_nonneg (by decide) (sq_nn _))
      (hu t ht pt) (hu v hv pv) (ps (row A v))
      ((band t ht pt).background_error hm hk budget) ((band v hv pv).background_error hm hk budget)
      (Schur.cauchy B a ps (row A t) (row A v))
  have eq : B.K a x = Average.total (rest u s) (fun t => w t * U t) :=
    Schur.K_sum_right B (rest u s) w (row A) a
  have inner (t : Fin n) (ht : t ∈ rest u s) (pt : 0 < w t) :
      Q * Schur.M B a (row A t) x ≤ C * B.K a x * U t := by
    rw [eq,Int.mul_right_comm C,show Schur.M B a (row A t) x = _ from
      Schur.M_sum_right B a (rest u s) w (row A) (row A t)]
    apply weighted_le _ _ _ _ _ _ hw
    intro v hv pv
    rw [Int.mul_assoc C]
    exact pair t ht pt v hv pv
  change Q * Schur.M B a x x ≤ C * (B.K a x * B.K a x)
  rw [← Int.mul_assoc C]
  have outer := weighted_le (rest u s) w (fun t => Schur.M B a (row A t) x) U Q
    (C * B.K a x) hw inner
  rw [← eq] at outer
  rw [show Schur.M B a x x = _ from Schur.M_sum B a (rest u s) w (row A) x]
  exact outer

end Minc.Kernel
