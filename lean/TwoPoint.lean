import PathComplete
namespace Minc

/-- Only two constant groups of rows are needed in this estimate. -/
def TwoPointDrop : Prop :=
  ∀ R : Nat, 0 < R → ∃ M : Nat, 10^6 ≤ M ∧
    ∀ {n ℓ : Nat} {B : Matrix n} {U V : List (Fin n)} {a b : Fin n} {d : Int},
    (U++V).Nodup → U.length = ℓ → V.length = ℓ → a ∈ U → b ∈ V →
    (∀ i ∈ U, B i = B a) → (∀ j ∈ V, B j = B b) →
    0 < d → 100*d ≤ (per B:Int) →
    InBand B d a b → InBand B d b a →
    d*d ≤ (R:Int)*gapNum B a b →
    (M:Int)*per B*per B ≤ (ℓ:Int)*d*d →
    4*per (pooledMatrix B (U++V)) < per B * (U++V).length^(U++V).length

theorem gap_difference {n : Nat} (A : Matrix n) (a b : Fin n) :
    let P := (per A:Int)
    let X := (overlapNum A b a:Int)-P
    let Y := (overlapNum A a b:Int)-P
    gapNum A a b = -P*(X+Y)-X*Y := by
  unfold gapNum
  simp only [Int.add_mul,Int.mul_neg,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_comm]
  omega

theorem two_point_size (M P Q ℓ r p : Int)
    (hm : 0 ≤ M) (hp : 0 ≤ p) (hr : 0 < r) (pq : 0 < Q)
    (width : 1000*r ≤ P) (lo : M*P*P ≤ ℓ*r*r)
    (lower : P*Q ≤ 2*p) (upper : 2*p ≤ 4*(P*Q)) :
    0 < 2*Q*r ∧ 100*(2*Q*r) ≤ p ∧ M*p*p ≤ ℓ*(2*Q*r)*(2*Q*r) := by
  have w := Int.mul_le_mul_of_nonneg_right width (Int.le_of_lt pq)
  rw [Int.mul_assoc,Int.mul_comm r Q] at w
  rw [Int.mul_assoc 2 Q]
  have a := Int.mul_pos pq hr
  refine ⟨by omega,by omega,?_⟩
  have b := Int.mul_self_le_mul_self hp (show p ≤ 2*(P*Q) by omega)
  rw [Int.mul_assoc M]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left b hm)
  have g := Int.mul_le_mul_of_nonneg_right lo (Int.mul_nonneg (show 0 ≤ 2*Q by omega) (show 0 ≤ 2*Q by omega))
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using g
end Minc
