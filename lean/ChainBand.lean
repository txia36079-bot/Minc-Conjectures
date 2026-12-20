import Coordinate
import GapScale

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u t v : Fin n} {e : Int}

theorem chain_scalar (P e d X Y : Int) (hp : 0 < P) (nn : 0 ≤ e)
    (width : 100000*e ≤ P) (hd : -(10*e) ≤ d-P ∧ d-P ≤ 10*e)
    (hy : -(10*e) ≤ Y-P ∧ Y-P ≤ 10*e)
    (h : -(30*e*X) ≤ P*X-d*Y ∧ P*X-d*Y ≤ 30*e*X) :
    -(100*e) ≤ X-P ∧ X-P ≤ 100*e := by
  have d0 : 0 ≤ d := by omega
  have l := Int.mul_le_mul_of_nonneg_left hy.1 d0
  have r := Int.mul_le_mul_of_nonneg_left hy.2 d0
  have a := Int.mul_le_mul_of_nonneg_right hd.1 (Int.le_of_lt hp)
  have b := Int.mul_le_mul_of_nonneg_right hd.2 (Int.le_of_lt hp)
  have c := Int.mul_le_mul_of_nonneg_left (show d ≤ 2*P by omega) nn
  have w := Int.mul_le_mul_of_nonneg_right width nn
  have m := Int.mul_nonneg nn nn
  rw [Int.mul_neg,Int.mul_left_comm d 10,Int.mul_sub,Int.mul_comm d e] at l
  rw [Int.mul_left_comm d 10,Int.mul_sub,Int.mul_comm d e] at r
  rw [Int.neg_mul,Int.mul_assoc 10,Int.sub_mul] at a
  rw [Int.mul_assoc 10,Int.sub_mul] at b
  rw [Int.mul_left_comm e 2] at c
  rw [Int.mul_assoc 100000,Int.mul_comm P e] at w
  rw [Int.mul_assoc 30] at h
  constructor
  · apply Int.le_of_mul_le_mul_left _ (show 0 < P+30*e by omega)
    simp only [Int.add_mul, Int.mul_sub, Int.mul_neg, Int.mul_left_comm P 100,
      Int.mul_assoc 30, Int.mul_left_comm e 100, Int.mul_comm P e]
    omega
  · apply Int.le_of_mul_le_mul_left _ (show 0 < P-30*e by omega)
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_left_comm P 100,
      Int.mul_assoc 30, Int.mul_left_comm e 100, Int.mul_comm P e]
    omega

theorem chain_sq (a b : Int) (hb : 0 ≤ b) (h : a*a ≤ b*b) : a ≤ b := by
  apply Int.le_of_not_gt
  intro e
  have l := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt e) hb
  have r := Int.mul_lt_mul_of_pos_left e (Int.lt_of_le_of_lt hb e)
  omega

theorem chain_total (xs : List (Fin n)) (P d r : Int)
    (f g w : Fin n → Nat)
    (h : ∀ i, -(r*f i) ≤ P*f i-d*g i ∧ P*f i-d*g i ≤ r*f i) :
    let X := (Laplace.sum xs (fun i => w i * f i) : Int)
    let Y := (Laplace.sum xs (fun i => w i * g i) : Int);
    -(r*X) ≤ P*X-d*Y ∧ P*X-d*Y ≤ r*X := by
  induction xs with
  | nil => simp [Laplace.sum]
  | cons i xs ih =>
    have l := Int.mul_le_mul_of_nonneg_left (h i).1 (Int.ofNat_nonneg (w i))
    have u := Int.mul_le_mul_of_nonneg_left (h i).2 (Int.ofNat_nonneg (w i))
    simp only [Int.mul_neg, Int.mul_sub, Int.mul_left_comm (w i : Int) r,
      Int.mul_left_comm (w i : Int) P,Int.mul_left_comm (w i : Int) d] at l u
    simp only [Laplace.sum,List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_mul,
      Int.mul_add] at ih ⊢
    omega

/-- Transport a directed overlap bound across a second directed edge.
No assumptions on the reverse overlaps are needed. -/
theorem chain_band (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (nn : 0 ≤ e) (width : 100000*e ≤ (per A : Int))
    (floor : (per A : Int)*per A ≤ (k:Int)*(e*e))
    (h1 : InBand A (10*e) u t) (h2 : InBand A (10*e) t v) :
    InBand A (100*e) u v := by
  by_cases eq : u = t
  · subst u
    unfold InBand at *
    omega
  have pos := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have hd : 0 < overlapNum A u t :=
    Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower (by omega) hk u t)
  have floor' : (per A : Int)*per A ≤ (k:Int)*(10*e*(10*e)) := by
    have h := Int.mul_le_mul (show e ≤ 10*e by omega) (show e ≤ 10*e by omega)
      nn (by omega)
    exact Int.le_trans floor (Int.mul_le_mul_of_nonneg_left h (Int.ofNat_nonneg k))
  have gs := gap_scale hm budget eq (by omega) (by omega) floor' h1
  rw [show 3*(10*e) = 30*e by omega] at gs
  apply chain_scalar _ _ _ _ _ pos nn width h1 h2
  apply chain_total _ _ _ _ (fun i => minor A [u] [i]) (fun i => minor A [t] [i]) (A v)
  intro i
  let x := (minor A [u] [i] : Int)
  have hx : 0 ≤ x := Int.ofNat_nonneg _
  have hy := Int.mul_nonneg (show 0 ≤ 30*e by omega) hx
  have bound : tiltNum A u t i * tiltNum A u t i ≤ 30*e*x*(30*e*x) := by
    apply Int.le_trans (tilt_bound A u t i eq hd)
    rw [show 30*e*x*(30*e*x) = 30*e*(30*e)*(x*x) by ac_rfl]
    exact Int.mul_le_mul_of_nonneg_right gs (Int.mul_nonneg hx hx)
  have lo := chain_sq (-(tiltNum A u t i)) _ hy (by rw [Int.neg_mul_neg]; exact bound)
  have hi := chain_sq _ _ hy bound
  change -(30*e*x) ≤ tiltNum A u t i ∧ tiltNum A u t i ≤ 30*e*x
  omega

end Minc
