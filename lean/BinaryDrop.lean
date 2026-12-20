import BinarySign
import TwoPointPool
import TwoPointCenter
import EndpointReduction

namespace Minc
open Stable

def BinaryDrop : Prop :=
  ∀ R : Nat, 0 < R → ∃ M : Nat, 10^6 ≤ M ∧
    ∀ (ℓ : Nat) (F : Nat → Nat) (d : Int), 0 < ℓ →
    BinarySign (2*ℓ) F → 0 < d → 100*d ≤ (F ℓ:Int) →
    Grid.bounded d ((F (ℓ+1):Int)-F ℓ) →
    Grid.bounded d ((F (ℓ-1):Int)-F ℓ) →
    d*d ≤ (R:Int)*((F ℓ:Int)*F ℓ-(F (ℓ-1):Int)*F (ℓ+1)) →
    (M:Int)*F ℓ*F ℓ ≤ (ℓ:Int)*d*d →
    4*(binary (2*ℓ) F (GI.real 1) (GI.real 1)).re < (F ℓ:Int)*2^(2*ℓ)
end Minc
