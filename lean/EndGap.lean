import GridBound
namespace Minc
open Grid

private theorem eg_mul {a b x y : Int} (h : bounded a x) (g : bounded b y) :
    bounded (a*b) (x*y) := by
  rw [bounded_iff] at *
  rw [Int.natAbs_mul, Int.natCast_mul]
  exact Int.mul_le_mul h g (Int.ofNat_nonneg _) (by omega)

private theorem eg_shrink {T a b x : Int} (ha : 0 ≤ a) (ht : b ≤ T)
    (h : bounded (b*a) (T*x)) (pt : 0 < T) : bounded a x := by
  rw [bounded_scaled_iff _ _ _ (Int.le_of_lt pt)] at h
  rw [bounded_iff]
  exact Int.le_of_mul_le_mul_left (Int.le_trans h (Int.mul_le_mul_of_nonneg_right ht ha)) pt

private theorem eg_core (A H R T B C p x y : Int)
    (pa : 0 < A) (ph : 0 < H) (pr : 0 < R) (ht : 10^85*R ≤ T)
    (hb : bounded H B) (hc : bounded H C)
    (gap : H*H ≤ R*(-A*(B+C)-B*C)) (hp : bounded A (T*(p-A)))
    (hx : bounded (10^40*H) (T*(x-B))) (hy : bounded (10^40*H) (T*(y-C)))
    (hs : bounded (10^80*(H*H)) (T*(A*(x+y-(B+C))))) :
    H*H ≤ 2*R*(-p*(x+y)-x*y) ∧ bounded (2*H) x ∧ bounded (2*H) y := by
  have pt : 0 < T := by omega
  have hh := Int.mul_pos ph ph
  let G := -A*(B+C)-B*C
  change H*H ≤ R*G at gap
  have pg : 0 ≤ G := by
    apply Int.le_of_mul_le_mul_left _ pr
    rw [Int.mul_zero]
    omega
  have small := eg_shrink (Int.le_of_lt hh) (by omega) hs pt
  have bc := eg_mul hb hc
  have ax : bounded (G+2*(H*H)) (A*(x+y)) := by
    unfold bounded at *
    unfold G at *
    rw [Int.mul_sub] at small
    rw [Int.neg_mul] at pg ⊢
    omega
  have pe : bounded (G+2*(H*H)) (T*(p-A)*(x+y)) := by
    have h := eg_mul hp ax
    rw [show T*(p-A)*(A*(x+y)) = A*(T*(p-A)*(x+y)) by ac_rfl,
      bounded_scaled_iff _ _ _ (Int.le_of_lt pa)] at h
    exact (bounded_iff _ _).mpr (Int.le_of_mul_le_mul_left h pa)
  have bx : bounded (2*H) x := by
    have h := eg_shrink (Int.le_of_lt ph) (by omega) hx pt
    unfold bounded at *
    omega
  have by' : bounded (2*H) y := by
    have h := eg_shrink (Int.le_of_lt ph) (by omega) hy pt
    unfold bounded at *
    omega
  refine ⟨?_,bx,by'⟩
  have ex := eg_mul hx by'
  have ey := eg_mul hy hb
  rw [show 10^40*H*(2*H) = 2*(10^40*(H*H)) by ac_rfl] at ex
  rw [Int.mul_assoc] at ey
  have eq : T*(-p*(x+y)-x*y) = T*G - T*(p-A)*(x+y) - T*(A*(x+y-(B+C))) -
      T*(x-B)*y - T*(y-C)*B := by
    unfold G
    simp only [Int.neg_mul,Int.mul_neg,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
      Int.mul_comm,Int.mul_left_comm]
    omega
  have est : (T-1)*G - 10^81*(H*H) ≤ T*(-p*(x+y)-x*y) := by
    rw [eq, Int.sub_mul, Int.one_mul]
    unfold bounded at ex ey hs pe
    omega
  have h := Int.mul_le_mul_of_nonneg_left est (Int.le_of_lt pr)
  have g := Int.mul_le_mul_of_nonneg_left gap (show 0 ≤ T-1 by omega)
  have w := Int.mul_le_mul_of_nonneg_right ht (Int.le_of_lt hh)
  rw [Int.mul_sub, Int.mul_left_comm R (T-1), Int.mul_left_comm R (10^81), Int.mul_left_comm R T] at h
  rw [Int.sub_mul, Int.one_mul] at g
  rw [Int.mul_assoc] at w
  apply Int.le_of_mul_le_mul_left _ pt
  rw [Int.mul_assoc 2, Int.mul_left_comm T 2]
  have base := Int.mul_le_mul_of_nonneg_right (show 1 ≤ R by omega) (Int.le_of_lt hh)
  rw [Int.one_mul] at base
  omega

theorem end_gap (P R Q T r p x y X Y : Int) (pp : 0 < P) (pr : 0 < R)
    (pq : 0 < Q) (hr : 0 < r) (ht : 10^85*R ≤ T)
    (hX : bounded r X) (hY : bounded r Y)
    (gap : r*r ≤ R*(-P*(X+Y)-X*Y)) (hp : bounded (Q*P) (T*(p-Q*P)))
    (hx : bounded (10^40*Q*r) (T*(x-Q*X))) (hy : bounded (10^40*Q*r) (T*(y-Q*Y)))
    (hs : bounded (10^80*Q*r*r) (T*P*(x+y-Q*(X+Y)))) :
    Q*Q*r*r ≤ 2*R*(-p*(x+y)-x*y) ∧ bounded (2*Q*r) x ∧ bounded (2*Q*r) y := by
  have q : bounded Q Q := by unfold bounded; omega
  rw [show Q*Q*r*r = Q*r*(Q*r) by ac_rfl,Int.mul_assoc 2 Q]
  rw [Int.mul_assoc (10^40)] at hx hy
  refine eg_core (Q*P) _ _ _ (Q*X) (Q*Y) _ _ _ (Int.mul_pos pq pp) (Int.mul_pos pq hr)
    pr ht (eg_mul q hX) (eg_mul q hY) ?_ hp hx hy ?_
  · have h := Int.mul_le_mul_of_nonneg_left gap (Int.le_of_lt (Int.mul_pos pq pq))
    simp only [Int.neg_mul,Int.mul_neg,Int.mul_sub,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at h ⊢
    exact h
  · have h := eg_mul q hs
    rw [← Int.mul_add,show 10^80*(Q*r*(Q*r)) = Q*(10^80*Q*r*r) by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm],
      show T*(Q*P*(x+y-Q*(X+Y))) = Q*(T*P*(x+y-Q*(X+Y))) by ac_rfl]
    exact h
end Minc
