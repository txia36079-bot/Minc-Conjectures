import WeightedKernel
import WeightedRow
import WeightMass

namespace Minc.Kernel
open Average
variable {n : Nat} (A : Matrix n) (u s i : Fin n)

theorem total_scale {ι : Type} (xs : List ι) (w f : ι → Int) (c : Int) :
    total xs (fun t => w t * (c*f t)) = c * total xs (fun t => w t*f t) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.mul_add] at *
    rw [ih,Int.mul_left_comm (w a) c]

theorem mean_energy (b : Fin n → Int) (D : Int)
    (hb : ∀ t ∈ rest u s, 0 < A t i → b t * gNum A u s t i = D)
    (z : Fin n → Int) (hz : H A u s (unitZ i) z = 0) (c : Int) :
    total (rest u s) (fun t => (A t i:Int)*b t*(c*schur A u s t i z z)) =
      c*(D*(-H A u s z z)) := by
  rw [total_scale _ (fun t => (A t i:Int)*b t) (fun t => schur A u s t i z z),
      weighted_kernel A u s i b D hb z z hz,hz,Int.mul_zero,Int.zero_sub]

theorem mean_cancel (P D W C X Y : Int) (hd : 0 < D)
    (h : (2*(P*P*(D*X)))*(2*(P*P*(D*X))) ≤
      W*W*(C*C*(D*D)*(D*Y)*W)) :
    (2*(P*P*X))*(2*(P*P*X)) ≤ C*C*W*W*W*D*Y := by
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hd hd)
  calc
    _ = (2*(P*P*(D*X)))*(2*(P*P*(D*X))) := by ac_rfl
    _ ≤ _ := h
    _ = _ := by ac_rfl
end Minc.Kernel
