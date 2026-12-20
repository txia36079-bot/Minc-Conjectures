import BinaryDrop
import PBBase
import CentralChoose

namespace Minc.PB
open Stable

def Representation : Prop :=
  ∀ (m : ℕ) (F : ℕ → ℕ), BinarySign m F → (∃ k ≤ m, 0 < F k) →
    ∀ x : ℝ, 0 < x → ∃ (ps : List ℝ) (Z : ℝ), valid ps ∧ 0 < Z ∧
    (∀ j : ℕ, (m.choose j:ℝ)*F j = Z*x^j*law ps j) ∧
    ((binary m F (GI.real 1) (GI.real 1)).re:ℝ) =
      Z*(ps.map (fun p => 1-p+p*x)).prod
end Minc.PB
