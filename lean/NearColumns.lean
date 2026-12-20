import LocalSecond

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {e : Int}

/-- On the union of the row supports the witnessing row can be taken to
be one of the two given rows. -/
theorem near_columns (nn : 0 ≤ e)
    (forward : InBand A (10*e) u s) (reverse : InBand A (10*e) s u) :
    ∀ j, 0 < A u j ∨ 0 < A s j → ColumnClose A e u s j := by
  have diag (r : Fin n) : InBand A (100*e) r r := by
    have eq : overlapNum A r r = per A := (laplace_row A r).symm
    unfold InBand
    rw [eq]
    omega
  have us : InBand A (100*e) u s := by unfold InBand at forward ⊢; omega
  have su : InBand A (100*e) s u := by unfold InBand at reverse ⊢; omega
  intro j hj
  rcases hj with hu | hs
  · exact ⟨u,hu,diag u,diag u,su,us⟩
  · exact ⟨s,hs,us,su,diag s,diag s⟩

private theorem reverse_scalar (P k d f e : Int) (hp : 0 < P) (hk : 0 < k)
    (nn : 0 ≤ e) (width : 2*e ≤ P) (floor : P*P ≤ k*(e*e))
    (band : -e ≤ d-P ∧ d-P ≤ e) (gap : 0 ≤ P*P-d*f)
    (sum : k*P + k*P ≤ k*(d+f) + 2*P) :
    -(10*e) ≤ f-P ∧ f-P ≤ 10*e := by
  have pe := Int.mul_le_mul_of_nonneg_left (show e ≤ P by omega) nn
  have floor' := Int.le_trans floor (Int.mul_le_mul_of_nonneg_left pe (Int.le_of_lt hk))
  rw [← Int.mul_assoc] at floor'
  have kp : P ≤ k*e := Int.le_of_mul_le_mul_right floor' hp
  have ke := Int.mul_nonneg (Int.le_of_lt hk) nn
  have kd := Int.mul_le_mul_of_nonneg_left (show d ≤ P+e by omega) (Int.le_of_lt hk)
  rw [Int.mul_add] at kd sum
  constructor
  · apply Int.le_of_mul_le_mul_left _ hk
    rw [Int.mul_sub,Int.mul_neg,Int.mul_left_comm k 10]
    omega
  · have dp : 0 < d := by omega
    have a := Int.mul_le_mul_of_nonneg_left (show P ≤ d+e by omega) (Int.le_of_lt hp)
    have b := Int.mul_le_mul_of_nonneg_right (show P ≤ 2*d by omega) nn
    rw [Int.mul_add,Int.mul_comm P d] at a
    rw [Int.mul_assoc] at b
    have de := Int.mul_nonneg (Int.le_of_lt dp) nn
    apply Int.le_of_mul_le_mul_left _ dp
    rw [Int.mul_sub,Int.mul_left_comm d 10]
    omega

theorem reverse_band (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A : Int)*per A ≤ (k:Int)*(e*e)) (band : InBand A e u s) :
    InBand A (10*e) s u := by
  have h := Int.ofNat_le.mpr (overlap_lower_sum A u s hm (by omega) hus)
  simp only [Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int) = 2 from rfl] at h
  exact reverse_scalar (per A) k (overlapNum A u s) (overlapNum A s u) e
    (Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))) (Int.ofNat_pos.mpr (by omega))
    nn (by omega) floor band (gap_nonneg A u s hus) h

theorem near_of_band (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A : Int)*per A ≤ (k:Int)*(e*e)) (band : InBand A e u s) :
    ∀ j, 0 < A u j ∨ 0 < A s j → ColumnClose A e u s j :=
  near_columns nn (by unfold InBand at band ⊢; omega)
    (reverse_band hus hm hk budget nn width floor band)

end Minc
