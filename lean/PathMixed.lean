import Schur
import GridBound

namespace Minc.Path
open Schur Grid
variable {ι : Type} (B : Form ι) (w d f : Vec ι)

private theorem prod {a b x y : Int} (hx : bounded a x) (hy : bounded b y) :
    bounded (a*b) (x*y) := by
  rw [bounded_iff,Int.natAbs_mul,Int.natCast_mul]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ((bounded_iff _ _).mp hx)
    (Int.ofNat_nonneg _)) (Int.mul_le_mul_of_nonneg_left ((bounded_iff _ _).mp hy)
      (by unfold bounded at hx; omega))

private theorem diag (P c e K : Int) (hp : 0 < P) (he : 0 < e) (hk : 0 < K)
    (ha : 0 < B.K w w) (ua : B.K w w ≤ 2*P)
    (hd : bounded (K*P*e) (c*B.K w d))
    (dd : bounded (K*P*e*e) (c*c*B.K d d)) :
    c*c*M B w d d ≤ 3*(K*K*P*P*e*e) := by
  have t := (prod hd hd).2
  have p := Int.mul_pos (Int.mul_pos (Int.mul_pos hk hp) he) he
  have g := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right
    (show 1 ≤ K from hk) (Int.le_of_lt p)) (Int.le_of_lt hp)
  rw [Int.one_mul, show P*(K*(K*P*e*e)) = K*K*P*P*e*e by ac_rfl] at g
  have l := Int.mul_le_mul_of_nonneg_left dd.1 (Int.le_of_lt ha)
  have u := Int.mul_le_mul_of_nonneg_right ua (Int.le_of_lt p)
  rw [Int.mul_neg] at l
  rw [Int.mul_assoc 2] at u
  rw [show K*P*e*(K*P*e) = K*K*P*P*e*e by ac_rfl] at t
  rw [M,Int.mul_sub,show c*c*(B.K w d*B.K w d) = c*B.K w d*(c*B.K w d) by ac_rfl,
    Int.mul_left_comm (c*c) (B.K w w)]
  omega

private theorem polar (x y : Int) (ps : ∀ z, 0 ≤ M B w z z) :
    bounded (x*x*M B w d d + y*y*M B w f f) (2*(x*y*M B w d f)) := by
  have p := ps (diff x y d f)
  have q := ps (diff x (-y) d f)
  simp only [M_lin,M_symm B w d (diff _ _ _ _),M_symm B w f (diff _ _ _ _),
    Int.mul_sub,Int.neg_mul,Int.mul_neg,← Int.mul_assoc,Int.mul_comm y x,M_symm B w f d] at p q
  unfold bounded
  omega

theorem mixed (P c a e r K : Int) (hp : 0 < P) (_hc : 0 < c) (ha : 0 < a)
    (he : 0 < e) (hr : 0 < r) (hk : 0 < K)
    (eq : a = B.K w w) (la : P ≤ 2*a) (ua : a ≤ 2*P)
    (hd : bounded (K*P*e) (c*B.K w d)) (hf : bounded (K*P*r) (c*B.K w f))
    (dd : bounded (K*P*e*e) (c*c*B.K d d)) (ff : bounded (K*P*r*r) (c*c*B.K f f))
    (ps : ∀ z, 0 ≤ M B w z z) :
    bounded (10*K*K*P*e*r) (c*c*B.K d f) := by
  subst a
  have h := polar B w d f (r*c) (e*c) ps
  have u := Int.mul_le_mul_of_nonneg_left (diag B w d P c e K hp he hk ha ua hd dd)
    (Int.le_of_lt (Int.mul_pos hr hr))
  have v := Int.mul_le_mul_of_nonneg_left (diag B w f P c r K hp hr hk ha ua hf ff)
    (Int.le_of_lt (Int.mul_pos he he))
  let L := K*K*P*P*e*r
  rw [show r*r*(c*c*M B w d d) = r*c*(r*c)*M B w d d by ac_rfl,
    show r*r*(3*(K*K*P*P*e*e)) = 3*(e*r*L) by unfold L; ac_rfl] at u
  rw [show e*e*(c*c*M B w f f) = e*c*(e*c)*M B w f f by ac_rfl,
    show e*e*(3*(K*K*P*P*r*r)) = 3*(e*r*L) by unfold L; ac_rfl] at v
  rw [show r*c*(e*c)*M B w d f = e*r*(c*c*M B w d f) by ac_rfl] at h
  have m : bounded (3*L) (c*c*M B w d f) := by
    unfold bounded at *
    constructor <;> apply Int.le_of_mul_le_mul_left _ (Int.mul_pos he hr)
    · rw [Int.mul_neg,Int.mul_left_comm _ 3]; omega
    · rw [Int.mul_left_comm _ 3]; omega
  have t := prod hd hf
  rw [show K*P*e*(K*P*r) = L by unfold L; ac_rfl,
    show c*B.K w d*(c*B.K w f) = c*c*(B.K w d*B.K w f) by ac_rfl] at t
  rw [M,Int.mul_sub,Int.mul_left_comm (c*c) (B.K w w)] at m
  let R := K*K*P*e*r
  have g := Int.mul_le_mul_of_nonneg_right la (show 0 ≤ R from
    Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hk hk) hp) he) hr))
  rw [show P*R = L by unfold R L; ac_rfl,Int.mul_assoc 2] at g
  rw [show 10*K*K*P*e*r = 10*R by unfold R; ac_rfl]
  unfold bounded at *
  constructor <;> apply Int.le_of_mul_le_mul_left _ ha
  · rw [Int.mul_neg,Int.mul_left_comm _ 10]; omega
  · rw [Int.mul_left_comm _ 10]; omega
end Minc.Path
