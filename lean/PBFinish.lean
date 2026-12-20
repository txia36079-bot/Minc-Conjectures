import PBCases
import PBFromSplits
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Minc.PB

theorem representation : Representation :=
  representation_of_splits (fun P => IsAlgClosed.splits P)

end Minc.PB

namespace Minc

theorem analytic_cases : AnalyticCases := cases_of_representation PB.representation

/-- Theorem 1.1 of the concise paper, including the uniform sparse descent statement. -/
theorem concise_main : SparseDescent ∧ LargeDegree :=
  of_cases analytic_cases

end Minc

#print axioms Minc.analytic_cases
#print axioms Minc.concise_main
