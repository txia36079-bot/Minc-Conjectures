import PairSquare

namespace Minc.BandTriple
open Kernel

private theorem normalize (P C D g h a b x y W : Int)
    (pg : 0 < g) (ph : 0 < h) (l : a*g = D) (r : b*h = D)
    (e : P*P*(g*x+h*y)*(P*P*(g*x+h*y)) ≤ C*C*(g*g*(h*h))*W) :
    (P*P*b*x+P*P*a*y)*(P*P*b*x+P*P*a*y) ≤ C*C*(D*D)*W := by
  have eq : g*h*(P*P*b*x+P*P*a*y) = D*(P*P*(g*x+h*y)) := by
    rw [Int.mul_add, Int.mul_add (P*P), Int.mul_add D]
    congr 1
    · rw [← r]; ac_rfl
    · rw [← l]; ac_rfl
  have d : 0 ≤ D*D := by
    by_cases h : 0 ≤ D
    · exact Int.mul_nonneg h h
    have n : 0 ≤ -D := by omega
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg n n
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.mul_pos pg ph) (Int.mul_pos pg ph))
  calc
    _ = g*h*(P*P*b*x+P*P*a*y)*(g*h*(P*P*b*x+P*P*a*y)) := by ac_rfl
    _ = D*D*(P*P*(g*x+h*y)*(P*P*(g*x+h*y))) := by rw [eq]; ac_rfl
    _ ≤ _ := Int.mul_le_mul_of_nonneg_left e d
    _ = _ := by ac_rfl

variable {n k q : Nat} {A : Matrix n} {u s t v : Fin n} {m : Int}

theorem pair_common (ht : BandTriple A k m u s t) (hv : BandTriple A k m u s v)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (width : 1000*m ≤ (per A : Int)) (i : Fin n) (z : Fin n → Int)
    (hz : ((List.finRange n).map fun j => z j * second A u s j i).sum = 0)
    (D : Int) (b : Fin n → Int) (bt : b t*gNum A u s t i = D) (bv : b v*gNum A u s v i = D) :
    let P := (per A : Int)
    let C := 440*440*8000*m*m
    let F := fun t v => P*P*b v*schur A u s t i (row A v) z
    (F t v + F v t)*(F t v + F v t) ≤ C*C*(D*D)*schur A u s t i z z := by
  intro P C F
  by_cases hvt : v = t
  · subst v
    have e : schur A u s t i (row A t) z = 0 := by
      unfold schur
      rw [Schur.M_symm,Schur.kernel]
    simp only [F,e,Int.mul_zero,Int.add_zero]
    have sq (x : Int) : 0 ≤ x*x := by
      by_cases h : 0 ≤ x
      · exact Int.mul_nonneg h h
      have n : 0 ≤ -x := by omega
      simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg n n
    exact Int.mul_nonneg (Int.mul_nonneg (sq C) (sq D))
      (schur_nonneg A u s t i ht.us ht.ut.symm ht.st.symm z)
  exact normalize P C D _ _ _ _ _ _ _ (ht.g_pos hm hk budget i) (hv.g_pos hm hk budget i)
    bt bv (ht.pair_square hv hvt hm hk budget width i z hz)
end Minc.BandTriple
