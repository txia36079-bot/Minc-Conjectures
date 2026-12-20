import BackgroundEntries
import GapScale

namespace Minc
open Kernel

private theorem sqScale (a x b y : Int) (nn : 0 ≤ a*x) (h : a*x ≤ b*y) :
    a*a*(x*x) ≤ b*b*(y*y) := by
  simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using
    Int.mul_le_mul h h nn (Int.le_trans nn h)

private theorem diagonal_scalar (P r d U V : Int) (hp : 0<P) (nn : 0≤r)
    (width : 1000*r≤P) (hd : -r≤d-P ∧ d-P≤r) (hU : -r≤U-P ∧ U-P≤r)
    (errnn : 0 ≤ U*U - d*V) (err : P*P*(U*U-d*V) ≤ 400*(r*r)*(U*U)) :
    P≤2*V ∧ V≤2*P ∧ U^2-d*V≤1000*r*r := by
  have pp := Int.mul_pos hp hp
  have rr := Int.mul_nonneg nn nn
  have lo := sqScale 9 P 10 U (by omega) (by omega)
  have hi := sqScale 10 U 11 P (by omega) (by omega)
  have ww := sqScale 1000 r 1 P (by omega) (by omega)
  have l := Int.mul_le_mul_of_nonneg_right (show 9*P≤10*d by omega) (Int.le_of_lt hp)
  have h := Int.mul_le_mul_of_nonneg_right (show 10*d≤11*P by omega) (Int.le_of_lt hp)
  rw [Int.mul_assoc, Int.mul_assoc] at l h
  have e : U*U - d*V ≤ 800*(r*r) := by
    apply Int.le_of_mul_le_mul_left _ pp
    have z := Int.mul_le_mul_of_nonneg_left (show U*U ≤ 2*(P*P) by omega)
      (Int.mul_nonneg (by decide : (0:Int)≤400) rr)
    exact Int.le_trans err (Int.le_trans z (by
      rw [show (800:Int)=400*2 by decide]; ac_nf; exact Int.le_refl _))
  have dp : 0<d := by omega
  refine ⟨Int.le_of_mul_le_mul_left ?_ dp, Int.le_of_mul_le_mul_left ?_ dp, ?_⟩
  · rw [Int.mul_left_comm d 2]; omega
  · rw [Int.mul_left_comm d 2]; omega
  · rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc 1000]; omega

variable {n k q : Nat} {A : Matrix n} {u s t : Fin n} {r : Int}

theorem row_diagonal (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (hus : u ≠ s) (nn : 0 ≤ r) (width : 1000*r ≤ (per A:Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(r*r))
    (us : InBand A r u s) (ut : InBand A r u t) (su : InBand A r s u)
    (st : InBand A r s t) (tu : InBand A r t u) (ts : InBand A r t s) :
    let P := (per A:Int)
    let X := H A u s (row A t) (row A t)
    let Y := H A u s (row A u) (row A t)
    let D := H A u s (row A u) (row A u)
    P ≤ 2*X ∧ X ≤ 2*P ∧ Y^2-D*X ≤ 1000*r*r := by
  dsimp only
  have hp : 0 < (per A:Int) := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have rr := Int.mul_nonneg nn nn
  by_cases et : t=u
  · subst t
    rw [background_uu A u s hus, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc 1000]
    unfold InBand at su
    omega
  by_cases es : t=s
  · subst t
    have e : H A u s (row A u) (row A s) = (per A:Int) := by
      rw [H,Hessian.form_symm]; exact background_su A u s hus
    rw [background_ss A u s hus, background_uu A u s hus,e,
      Int.mul_comm (overlapNum A s u:Int) (overlapNum A u s:Int),
      Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc 1000]
    have g := gap_scale hm budget hus nn width floor us
    unfold gapNum at g
    rw [show 3*r*(3*r)=9*(r*r) by rw [show (9:Int)=3*3 by decide]; ac_rfl] at g
    unfold InBand at us
    omega
  have ht : BandTriple A k r s u t :=
    ⟨hus.symm,Ne.symm es,Ne.symm et,by omega,floor,su,st,us,ut,ts,tu⟩
  have eq : H A u s = H A s u := by
    unfold H
    rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm, show rest s u = ((List.finRange n).erase s).erase u from (double_erase s u).symm, List.erase_comm u s]
  rw [eq, ht.background_diag, ht.overlap_H]
  have e₀ := ht.background_psd hm hk budget (row A t)
  have e := ht.background_error hm hk budget
  simp only [Schur.M,background_eval,ht.background_diag,ht.overlap_H] at e₀ e
  exact diagonal_scalar _ _ _ _ _ hp nn width su st e₀ e

end Minc
