import PolyTwo
import Pivot

namespace Minc.Stable
open DegreeSum Hessian
variable {n : Nat}

def line (t z : Fin n → Int) (X Y : GI) (i : Fin n) : GI :=
  X * GI.real (t i) + Y * GI.real (z i)

private theorem sum_int_real (l : List (Fin n)) (f : Fin n → Int) :
    GI.sum l (fun i => GI.real (f i)) = GI.real (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change GI.real (f i) + GI.sum l (fun j => GI.real (f j)) = _
    rw [ih,List.map_cons,List.sum_cons,GI.real_add]

private theorem line_pair (t z : Fin n → Int) (X Y : GI) (i j : Fin n) (w : Int) :
    line t z X Y i * line t z X Y j * GI.real w =
    X*X*GI.real (t i*t j*w) + X*Y*GI.real (t i*z j*w) +
    X*Y*GI.real (z i*t j*w) + Y*Y*GI.real (z i*z j*w) := by
  simp only [line,GI.real_mul,GI.add_mul,GI.mul_add,GI.mul_comm,GI.mul_assoc,
    GI.mul_left_comm,GI.add_assoc,GI.add_comm,GI.add_left_comm]

/-- Restriction of a two-free-column permanent to a Gaussian line.
The factor two counts both orders of each free pair. -/
theorem quad_eval (A : Matrix n) (rs cs : List (Fin n)) (hc : cs.Nodup)
    (hlen : cs.length = rs.length + 2) (t z : Fin n → Int) (X Y : GI) :
    let F := Hessian.form A rs cs
    GI.real 2 * poly A (line t z X Y) rs cs =
      GI.real (F t t)*X*X + GI.real (2*F t z)*X*Y + GI.real (F z z)*Y*Y := by
  rw [poly_two A _ rs cs hc hlen]
  simp only [line_pair,sum_plus,sum_factor,sum_int_real]
  change X*X*GI.real (form A rs cs t t) + X*Y*GI.real (form A rs cs t z) +
    X*Y*GI.real (form A rs cs z t) + Y*Y*GI.real (form A rs cs z z) = _
  rw [form_symm A rs cs z t]
  rw [show (2 : Int) = 1+1 by decide, Int.add_mul,Int.one_mul,GI.real_add]
  simp only [GI.add_mul,GI.mul_add,GI.mul_assoc,GI.mul_left_comm,GI.mul_comm,GI.add_assoc]

end Minc.Stable
