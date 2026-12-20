import StageForm
import StageGrad

namespace Minc.Path
set_option exponentiation.threshold 1000
set_option maxRecDepth 4096

theorem error_estimate {W : Nat} (hw : 10^500 ≤ W) : ErrorEstimate W := by
  refine ⟨10^330,?_⟩
  intro T ht n k q ℓ A U V e r L _ cond N t time drift
  have s : Stage A (meanPath A U V N t) U V k q ℓ W N t e r T L ((N:Int)*U.length) :=
    ⟨cond,rfl,rfl,drift,Nat.le_of_lt time,by omega,Int.ofNat_le.mpr ht,hw⟩
  intro i hi
  cases i with
  | mass => exact s.mass_error (by decide)
  | grad a u v =>
    obtain ⟨ha,hu,hv,uv⟩ := hi
    exact s.grad_error ha hu hv uv (by decide)
  | form a b u v =>
    obtain ⟨ha,hb,hu,hv,ab,uv⟩ := hi
    exact s.form_error ha hb hu hv ab uv (by decide)

theorem step_estimate {W : Nat} (hw : 10^500 ≤ W) : StepEstimate W :=
  step_of_errors (error_estimate hw)

/-- Uniform drift from the original matrix to the two group means. -/
theorem mean_drift {n k q ℓ W : Nat} {A : Matrix n} {U V : List (Fin n)}
    {e r T L : Int} (h : Conditions A U V k q ℓ W e r L)
    (hw : 10^500 ≤ W) (ht : 1000 ≤ T) (large : 12*T*10^330 ≤ L) :
    Drift A (meanPath A U V 1 1) U V e r T U.length := by
  apply endpoint h
  intro N t time drift
  have s : Stage A (meanPath A U V N t) U V k q ℓ W N t e r T L ((N:Int)*U.length) :=
    ⟨h,rfl,rfl,drift,Nat.le_of_lt time,by omega,ht,hw⟩
  apply h.step (by omega) large (Int.le_of_lt s.pc)
  intro i hi
  cases i with
  | mass => exact s.mass_error (by decide)
  | grad a u v =>
    obtain ⟨ha,hu,hv,uv⟩ := hi
    exact s.grad_error ha hu hv uv (by decide)
  | form a b u v =>
    obtain ⟨ha,hb,hu,hv,ab,uv⟩ := hi
    exact s.form_error ha hb hu hv ab uv (by decide)

theorem of_endpoint {W : Nat} (hw : 10^500 ≤ W) (drop : EndpointDrop W) :
    SparseDescent ∧ LargeDegree :=
  of_path (Nat.le_trans (by decide) hw) (step_estimate hw) drop
end Minc.Path
