import PathIndex
import PathStart

namespace Minc.Path
open Grid Kernel
variable {n : Nat}

def radius (U V : List (Fin n)) (e r : Int) (u v : Fin n) :=
  if (u ∈ U ∧ v ∈ U) ∨ (u ∈ V ∧ v ∈ V) then e else r

def scale (A : Matrix n) (U V : List (Fin n)) (e r : Int) : Index n → Int
  | .mass => per A
  | .grad _ u v => radius U V e r u v
  | .form _ _ u v => radius U V e r u v * radius U V e r u v

theorem scale_pos (A : Matrix n) (U V : List (Fin n)) {e r : Int}
    (hp : 0 < per A) (he : 0 < e) (hr : 0 < r) (i : Index n) :
    0 < scale A U V e r i := by
  have h (u v) : 0 < radius U V e r u v := by unfold radius; split <;> assumption
  cases i with
  | mass => exact Int.ofNat_pos.mpr hp
  | grad _ u v => exact h u v
  | form _ _ u v => exact Int.mul_pos (h u v) (h u v)

theorem start (A : Matrix n) (U V : List (Fin n)) (N : Nat)
    (size : U.length = V.length) (i : Index n) (hi : valid (U++V) i) :
    value A (meanPath A U V N 0) i = ((N:Int)*U.length)^degree i * value A A i := by
  cases i with
  | mass =>
    simp only [value,degree,per_start A U V N size,Int.natCast_mul,Int.natCast_pow]
  | grad a u v =>
    simp only [value,degree,gradient_start A U V N size,
      List.length_erase_of_mem (Laplace.member a),List.length_finRange]
  | form a b u v =>
    have ab : a ≠ b := hi.2.2.2.2.1
    have len : (rest a b).length = n-2 := by
      have h := two_length a b ab
      rw [List.length_finRange,double_erase] at h
      unfold rest
      omega
    simp only [value,degree,len,hessian_start A U V N size a b ab]
    ac_rfl
end Minc.Path
