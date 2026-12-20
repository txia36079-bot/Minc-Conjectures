import Std

namespace Minc.Cubic
/- Symmetric trilinear form after a common denominator is cleared.
Only additivity, subtraction and symmetry are needed. -/
structure Form (V : Type) [Add V] [Sub V] where
  L : V → V → V → Int
  add : ∀ x y z w, L (x+y) z w = L x z w + L y z w
  sub : ∀ x y z w, L (x-y) z w = L x z w - L y z w
  flip : ∀ x y z, L x y z = L y x z
  rot : ∀ x y z, L x y z = L z x y

variable {V : Type} [Add V] [Sub V] (F : Form V)
def cube (z : V) := F.L z z z

theorem add₂ (x y z w : V) : F.L x (y+z) w = F.L x y w + F.L x z w := by
  rw [F.flip, F.add, F.flip y, F.flip z]
theorem sub₂ (x y z w : V) : F.L x (y-z) w = F.L x y w - F.L x z w := by
  rw [F.flip, F.sub, F.flip y, F.flip z]
theorem add₃ (x y z w : V) : F.L x y (z+w) = F.L x y z + F.L x y w := by
  rw [F.rot, F.add, ← F.rot x y z, ← F.rot x y w]
theorem sub₃ (x y z w : V) : F.L x y (z-w) = F.L x y z - F.L x y w := by
  rw [F.rot, F.sub, ← F.rot x y z, ← F.rot x y w]

theorem polarization (z d : V) :
    cube F (z+d) + cube F (z-d) - 2 * cube F z = 6 * F.L d d z := by
  simp only [cube, F.add, F.sub, add₂, sub₂, add₃, sub₃]
  have a := F.rot z d d
  have b := F.rot d z d
  omega

/-- On h-perp the two Schur contributions are -L(p,p,z) and -L(q,q,z). -/
theorem cancel (p q z : V) (hz : F.L p q z = 0) :
    -F.L p p z - F.L q q z = -F.L (p-q) (p-q) z := by
  rw [F.sub, sub₂, sub₂, F.flip q p]
  omega

def bounded (B x : Int) := -B ≤ x ∧ x ≤ B

theorem pair_bound (p q z : V) (B : Int) (hz : F.L p q z = 0)
    (h₀ : bounded B (cube F z))
    (h₁ : bounded B (cube F (z+(p-q))))
    (h₂ : bounded B (cube F (z-(p-q)))) :
    bounded (2*B) (3 * (-F.L p p z - F.L q q z)) := by
  rw [cancel F p q z hz]
  have h := polarization F z (p-q)
  unfold bounded at *
  omega
end Minc.Cubic
