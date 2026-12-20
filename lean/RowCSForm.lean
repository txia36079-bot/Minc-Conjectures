import RowCS
import SchurCS

namespace Minc

/-- Transfer the row estimate using the positive semidefinite Schur
complement at the reference vector w. -/
theorem row_cs_form {ι : Type} (B : Schur.Form ι) (w t d : Schur.Vec ι)
    (ps : ∀ v, 0 ≤ Schur.M B w v v) (P r e L C : Int)
    (hp : 0 < P) (hr : 0 ≤ r) (width : 1000*r ≤ P) (he : 0 ≤ e)
    (hL : 1 ≤ L) (hC : 1 ≤ C)
    (ha : 0 < B.K w w) (lower : P ≤ 2*B.K w w) (upper : B.K w w ≤ 2*P)
    (hb : 0 ≤ B.K w t) (cap : B.K w t ≤ 2*P)
    (gap : Schur.M B w t t ≤ 1000*r*r)
    (hx : -(L*e) ≤ B.K w d ∧ B.K w d ≤ L*e)
    (hz : P*(-B.K d d) ≤ C*e*e) :
    -(10*(L+C))*e ≤ B.K t d ∧ B.K t d ≤ 10*(L+C)*e := by
  apply row_cs P r e L C (B.K w w) (B.K w t) (Schur.M B w t t)
    (B.K w d) (B.K t d) (-B.K d d)
    hp hr width he hL hC ha lower upper hb cap (ps t) gap hx hz
  simpa only [Schur.M,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_neg,
    Int.sub_eq_add_neg] using Schur.cauchy B w ps t d

end Minc
