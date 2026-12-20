import PBConcentration

namespace Minc
open Path
set_option exponentiation.threshold 1000

theorem cases_of_representation (rep : PB.Representation) : AnalyticCases := by
  have drop := two_point_of_binary (PB.binary_of_representation rep)
  have hw : 1000 ≤ (10:Nat)^500 := by decide
  have endpt := endpoint_of_two_point (W := 10^500) (Nat.le_refl _) drop
  have groups := groups_of_path hw (step_estimate (Nat.le_refl _)) endpt
  have extreme := extreme_of_groups_at _ hw groups
  exact cases_of_localization (localization_of_compression (compression_of_extreme extreme))
end Minc
