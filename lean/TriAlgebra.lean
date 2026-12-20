import PolarThree
import Cubic

namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

/- Activate the pointwise operations with open scoped Minc.Stable. -/
scoped instance vecAdd : Add (Fin n → Int) := ⟨fun x y i => x i + y i⟩
scoped instance vecSub : Sub (Fin n → Int) := ⟨fun x y i => x i - y i⟩

private theorem map_plus (cs : List (Fin n)) (f g : Fin n → Int) :
    (cs.map fun i => f i + g i).sum = (cs.map f).sum + (cs.map g).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem map_minus (cs : List (Fin n)) (f g : Fin n → Int) :
    (cs.map fun i => f i - g i).sum = (cs.map f).sum - (cs.map g).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem map_times (cs : List (Fin n)) (b : Int) (f : Fin n → Int) :
    (cs.map fun i => b * f i).sum = b * (cs.map f).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem tri_add (x y z w : Fin n → Int) :
    tri A rs cs (fun i => x i + y i) z w = tri A rs cs x z w + tri A rs cs y z w := by
  simp only [tri_form, Int.add_mul, map_plus]

theorem tri_sub (x y z w : Fin n → Int) :
    tri A rs cs (fun i => x i - y i) z w = tri A rs cs x z w - tri A rs cs y z w := by
  simp only [tri_form, Int.sub_mul, map_minus]

/-- Specialization of the abstract polarization and cancellation lemmas. -/
def tri_as_form (hc : cs.Nodup) : Cubic.Form (Fin n → Int) where
  L := tri A rs cs
  add := tri_add A rs cs
  sub := tri_sub A rs cs
  flip := fun x y z => tri_flip A rs cs x y z hc
  rot := fun x y z => tri_rot A rs cs x y z hc

theorem tri_scale (a : Int) (x y z : Fin n → Int) :
    tri A rs cs (fun i => a * x i) y z = a * tri A rs cs x y z := by
  simp only [tri_form, Int.mul_assoc, map_times]

theorem tri_scale₂ (a : Int) (x y z : Fin n → Int) (hc : cs.Nodup) :
    tri A rs cs x (fun i => a * y i) z = a * tri A rs cs x y z := by
  rw [tri_flip A rs cs _ _ _ hc, tri_scale, tri_flip A rs cs y x z hc]

theorem tri_scale₃ (a : Int) (x y z : Fin n → Int) (hc : cs.Nodup) :
    tri A rs cs x y (fun i => a * z i) = a * tri A rs cs x y z := by
  rw [tri_rot A rs cs _ _ _ hc, tri_scale, ← tri_rot A rs cs x y z hc]

theorem tri_homogeneous (a b c : Int) (x y z : Fin n → Int) (hc : cs.Nodup) :
    tri A rs cs (fun i => a*x i) (fun i => b*y i) (fun i => c*z i) =
      a*b*c * tri A rs cs x y z := by
  rw [tri_scale, tri_scale₂ A rs cs _ _ _ _ hc, tri_scale₃ A rs cs _ _ _ _ hc]
  simp only [Int.mul_assoc]

theorem tri_cube_scale (a : Int) (x : Fin n → Int) (hc : cs.Nodup) :
    tri A rs cs (fun i => a*x i) (fun i => a*x i) (fun i => a*x i) =
      a^3 * tri A rs cs x x x := by
  rw [tri_homogeneous A rs cs _ _ _ _ _ _ hc]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

end Minc.Stable
