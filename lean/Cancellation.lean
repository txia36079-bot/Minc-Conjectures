import TripleCycle
import TripleLinear
import Residual
import ResidualUpper
namespace Minc

private theorem weaken (P m z : Int) (hm : 0 ≤ m) (hp : m < P)
    (h : P*z ≤ m*m) : (P-m)*z ≤ m*m := by
  by_cases e : 0 ≤ z
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega : P-m ≤ P) e) h
  have h' := Int.mul_nonneg (show 0 ≤ P-m by omega) (show 0 ≤ -z by omega)
  rw [Int.mul_neg] at h'
  have := Int.mul_nonneg hm hm
  omega

private theorem isolate (P m k a b c d e f u s t : Int)
    (hm : 0 ≤ m) (hp : m < P) (hk : 0 ≤ k)
    (h1 : P*(a+c-2*P) ≤ m*m) (h2 : P*(b+e-2*P) ≤ m*m)
    (h3 : P*(d+f-2*P) ≤ m*m)
    (h : k*(21*P - 3*(a+b+c+d+e+f) - (u+s+t)) ≤ 27*P)
    (v0 : -(4*(m*m)) ≤ (P-m)*(2*d-c-t))
    (v1 : -(4*(m*m)) ≤ (P-m)*(2*c-d-u))
    (v2 : -(4*(m*m)) ≤ (P-m)*(2*e-f-u))
    (v3 : -(4*(m*m)) ≤ (P-m)*(2*f-e-s))
    (v4 : -(4*(m*m)) ≤ (P-m)*(2*a-b-s))
    : k*((P-m)*(2*b-a-t)) ≤ 41*(k*(m*m)) + 54*((P-m)*P) := by
  have l := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ P-m by omega)
  rw [Int.mul_left_comm (P-m) k, Int.mul_left_comm (P-m) 27] at l
  have s1 := Int.mul_le_mul_of_nonneg_left (weaken _ _ _ hm hp h1) hk
  have s2 := Int.mul_le_mul_of_nonneg_left (weaken _ _ _ hm hp h2) hk
  have s3 := Int.mul_le_mul_of_nonneg_left (weaken _ _ _ hm hp h3) hk
  have t0 := Int.mul_le_mul_of_nonneg_left v0 hk
  have t1 := Int.mul_le_mul_of_nonneg_left v1 hk
  have t2 := Int.mul_le_mul_of_nonneg_left v2 hk
  have t3 := Int.mul_le_mul_of_nonneg_left v3 hk
  have t4 := Int.mul_le_mul_of_nonneg_left v4 hk
  simp only [Int.mul_sub,Int.mul_add,Int.mul_neg,Int.mul_left_comm _ 2,
    Int.mul_left_comm _ 3,Int.mul_left_comm _ 4,Int.mul_left_comm _ 21] at l s1 s2 s3 t0 t1 t2 t3 t4 ⊢
  omega

variable {n k q : Nat} {A : Matrix n} {u s t : Fin n}
def InBand (A : Matrix n) (m : Int) (u s : Fin n) :=
  -m ≤ (overlapNum A u s : Int) - per A ∧ (overlapNum A u s : Int) - per A ≤ m

/-- The excess of either directed bound over the three-row value
is quadratic in the band width, up to the finite-sampling error. -/
theorem LocalMinimum.triple_error (hm : LocalMinimum A k q) (hk : 0 < k) (budget : q*3 ≤ k)
    (hus : u ≠ s) (hut : u ≠ t) (hst : s ≠ t)
    {m : Int} (hp : m < per A)
    (a : InBand A m u s) (b : InBand A m u t) (c : InBand A m s u)
    (d : InBand A m s t) (e : InBand A m t u) (f : InBand A m t s) :
    let P := (per A : Int)
    let U := (overlapNum A u t : Int)
    let D := (overlapNum A u s : Int)
    let V := (triple A u s t (A t) (A t) (A t) : Int)
    0 ≤ U*U-V*D ∧ (k:Int)*((P-m)*(U*U-V*D)) ≤
      D*(45*((k:Int)*(m*m))+54*((P-m)*P)) := by
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := triple_cycle A u s t hus hut hst
  have mm : 0 ≤ m := by unfold InBand at a; omega
  have lo : (per A:Int)-m ≤ overlapNum A u s := by unfold InBand at a; omega
  refine ⟨Int.sub_nonneg_of_le v1, residual_upper _ _ _ _ _ _ hp (Int.ofNat_nonneg k)
    lo (residual_square _ _ _ _ b a) ?_⟩
  exact isolate _ _ _ _ _ _ _ _ _ _ _ _ mm hp (Int.ofNat_nonneg k)
    (overlap_deviation A u s m hus a c)
    (overlap_deviation A u t m hut b e)
    (overlap_deviation A s t m hst d f)
    (hm.triple_linear hk budget hus hut hst)
    (residual_lower _ _ _ _ _ hp d c v2)
    (residual_lower _ _ _ _ _ hp c d v3)
    (residual_lower _ _ _ _ _ hp e f v4)
    (residual_lower _ _ _ _ _ hp f e v5)
    (residual_lower _ _ _ _ _ hp a b v6)
end Minc
