import RawEnergy

namespace Minc.Raw
variable {n : Nat} (A : Matrix n) (u s : Fin n)

/-- Positive quadratic terms at the common integer scale. -/
def cost (x y : Fin n → Int) :=
  M A u s (gram A x) (gram A y) + (per A:Int)^2 * dot (image A x) (image A y)

theorem eliminate (K P G E X Y V F H : Int)
    (e : F = K*G-X-P*E) (h : H = K*X-Y-P*V) :
    Y+P*V = K*(K*G-P*E)-K*F-H := by
  rw [e,h,Int.mul_sub,Int.mul_sub,Int.mul_sub]
  omega
end Minc.Raw
