import AllDirections
import PerCancel

namespace Minc.Kernel
variable {n k q : Nat} {A : Matrix n} {u s v w : Fin n} {r e : Int}
  {S : Fin n → Prop}

theorem h_gradient (A : Matrix n) (v w : Fin n) (hvw : v ≠ w) (d : Fin n → Int) :
    H A v w (row A w) d = gradient A v d := by
  have e : H A v w (row A w) d = H A v w d (row A w) := Hessian.form_symm A _ _ _ _
  rw [e,h_entries,gradient]
  congr 2
  funext j
  rw [← background_is A v w j hvw,h_unit]
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [Int.mul_assoc] at ih
    simp only [List.map_cons,List.sum_cons,ih,Int.mul_add,Int.mul_assoc,second_symm A v w i j]

private theorem bound (P X Y D e : Int) (he : 0 ≤ e) (hp : 0 ≤ P) (hd : P ≤ 2*D)
    (neg : P*(-X) ≤ 10^15*e*e) (pos : 0 ≤ Y*Y-D*X)
    (hy : -(10^16)*e ≤ Y ∧ Y ≤ 10^16*e) :
    -(10^33)*e*e ≤ P*X ∧ P*X ≤ 10^33*e*e := by
  have ee := Int.mul_nonneg he he
  have yy : Y*Y ≤ (10^16*e)*(10^16*e) := by
    have low : 0 ≤ 10^16*e := Int.mul_nonneg (by decide) he
    by_cases h : 0 ≤ Y
    · exact Int.mul_le_mul hy.2 hy.2 h low
    rw [Int.neg_mul] at hy
    have a : -Y ≤ 10^16*e := by omega
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using
      Int.mul_le_mul a a (by omega) low
  rw [show (10^16*e)*(10^16*e) = 10^32*(e*e) by
    rw [show (10:Int)^32 = 10^16*10^16 by decide]; ac_rfl] at yy
  rw [Int.mul_neg,Int.mul_assoc] at neg
  rw [Int.mul_assoc, Int.mul_assoc (10^33)]
  by_cases h : 0 ≤ X
  · have z := Int.mul_le_mul_of_nonneg_right hd h
    rw [Int.mul_assoc] at z
    omega
  have z := Int.mul_nonpos_of_nonneg_of_nonpos hp (show X ≤ 0 by omega)
  omega

theorem direction_start (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (reg : RowRegion A k r S) (hu : S u) (hs : S s) (hv : S v) (hw : S w)
    (hus : u ≠ s) (hvw : v ≠ w) (us : InBand A e u s) (su : InBand A e s u)
    (he : 0 ≤ e) (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) :
    let d := Schur.diff 1 1 (row A u) (row A s);
    -(10^33)*e*e ≤ (per A:Int)*H A v w d d ∧ (per A:Int)*H A v w d d ≤ 10^33*e*e ∧
    -(10^16)*e ≤ gradient A v d ∧ gradient A v d ≤ 10^16*e := by
  intro d
  obtain ⟨neg,hy⟩ := all_directions hm hk budget reg hu hs hv hw hw hus hvw us su he floor
  have h := Raw.M_psd A v w hm hk budget hvw d
  simp only [Raw.M,Schur.M,background_eval,background_ss A v w hvw] at h
  have band := reg.band v w hv hw
  unfold InBand at band
  have width := reg.width
  have nn := reg.nn
  have z := bound _ _ _ _ e he (Int.ofNat_nonneg (per A)) (by omega : (per A:Int) ≤
    2*(overlapNum A v w:Int)) neg h hy
  rw [h_gradient A v w hvw] at hy
  exact ⟨z.1,z.2,hy⟩

end Minc.Kernel
