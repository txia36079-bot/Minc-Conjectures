import WeightedRow
import FormSum

namespace Minc.Kernel
variable {n : Nat} (A : Matrix n) (u s i : Fin n)

private theorem factor_total (l : List (Fin n)) (c : Int) (f : Fin n → Int) :
    c * Average.total l f = Average.total l (fun j => c * f j) := by
  induction l with
  | nil => simp [Average.total]
  | cons a l ih =>
    simp only [Average.total,List.map_cons,List.sum_cons,Int.mul_add] at *
    rw [ih]

theorem schur_mean (b : Fin n → Int) (z : Fin n → Int) (t : Fin n) :
    schur A u s t i (meanNumerator A u s i b) z =
      Average.total (rest u s) (fun v =>
        (A v i : Int)*b v*b v*schur A u s t i (row A v) z) :=
  Schur.M_sum (form A u s t i) (row A t) (rest u s)
    (fun v => (A v i : Int)*b v*b v) (row A) z

/-- Collapse the inner average into one evaluation of the Schur form. -/
theorem average_mean (b z : Fin n → Int) :
    Average.average (rest u s) (fun t => (A t i : Int)*b t)
      (fun t v => (per A : Int)*per A*b v*schur A u s t i (row A v) z) =
    (per A : Int)*per A*Average.total (rest u s) (fun t =>
      (A t i : Int)*b t*schur A u s t i (meanNumerator A u s i b) z) := by
  unfold Average.average
  rw [factor_total]
  apply congrArg (Average.total _)
  funext t
  rw [schur_mean,factor_total,factor_total]
  apply congrArg (Average.total _)
  funext v
  dsimp only
  ac_rfl

end Minc.Kernel
