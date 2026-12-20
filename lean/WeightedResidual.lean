import PointScalar
import Average

namespace Minc.Raw
open Average
variable {ι : Type}

theorem weighted_residual (xs : List ι) (w : ι → Nat) (b f : ι → Int)
    (P K U B L : Int)
    (h : ∀ t ∈ xs, 0 < w t →
      -B ≤ P*(K*b t*b t-U) ∧ P*(K*b t*b t-U) ≤ B)
    (hf : ∀ t, 0 < w t → -L ≤ f t ∧ f t ≤ L) :
    let X := total xs (fun t => (w t:Int)*b t*b t*f t)
    let Y := total xs (fun t => (w t:Int)*f t)
    let N := ((xs.map w).sum:Int)
    (-(N*(B*L)) ≤ P*(K*X-U*Y) ∧ P*(K*X-U*Y) ≤ N*(B*L)) := by
  induction xs with
  | nil => simp [total]
  | cons t xs ih =>
    have tail := ih (fun v hv => h v (List.mem_cons_of_mem t hv))
    have head :
        let z := P*(K*((w t:Int)*b t*b t*f t) - U*((w t:Int)*f t))
        (-((w t:Int)*(B*L)) ≤ z ∧ z ≤ (w t:Int)*(B*L)) := by
      by_cases pos : 0 < w t
      · have a := point_mul _ _ _ _ (h t (by simp) pos) (hf t pos)
        have lo := Int.mul_le_mul_of_nonneg_left a.1 (Int.ofNat_nonneg (w t))
        have hi := Int.mul_le_mul_of_nonneg_left a.2 (Int.ofNat_nonneg (w t))
        rw [Int.mul_neg] at lo
        intro z
        have e : z = (w t:Int)*(P*(K*b t*b t-U)*f t) := by
          unfold z
          simp only [Int.mul_sub,Int.sub_mul]
          congr 1 <;> ac_rfl
        rw [e]
        exact ⟨lo,hi⟩
      · simp [show w t = 0 by omega]
    simp only [total,List.map_cons,List.sum_cons,Int.natCast_add,Int.add_mul,Int.mul_add,
      Int.mul_sub] at tail head ⊢
    omega
end Minc.Raw
