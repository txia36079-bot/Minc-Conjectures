import PolarThree
import QuadEval
import Wronskian

namespace Minc.Stable
open DegreeSum
variable {n : Nat}

private theorem cast_real_sum (l : List (Fin n)) (f : Fin n → Int) :
    GI.sum l (fun i => GI.real (f i)) = GI.real (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change GI.real (f i) + GI.sum l (fun j => GI.real (f j)) = _
    rw [ih, List.map_cons, List.sum_cons, GI.real_add]

private theorem reorder (a b c d e f g h : GI) :
    a+(d+(c+(g+(b+(f+(e+h))))) ) = a+(b+(c+(d+(e+(f+(g+h))))) ) := by
  simp only [GI.add_assoc, GI.add_comm, GI.add_left_comm]

private theorem line_triplet (t z : Fin n → Int) (X Y : GI) (i j k : Fin n) (w : Int) :
    line t z X Y i * line t z X Y j * line t z X Y k * GI.real w =
      X*X*X*GI.real (t i*t j*t k*w) + X*X*Y*GI.real (t i*t j*z k*w) +
      X*X*Y*GI.real (t i*z j*t k*w) + X*X*Y*GI.real (z i*t j*t k*w) +
      X*Y*Y*GI.real (t i*z j*z k*w) + X*Y*Y*GI.real (z i*t j*z k*w) +
      X*Y*Y*GI.real (z i*z j*t k*w) + Y*Y*Y*GI.real (z i*z j*z k*w) := by
  simp only [line, GI.real_mul, GI.add_mul, GI.mul_add, GI.add_assoc]
  simp only [GI.mul_comm, GI.mul_assoc, GI.mul_left_comm]
  exact reorder _ _ _ _ _ _ _ _

/-- All six orderings of an unmatched triple contribute, and symmetry
identifies the three placements of a single copy of either vector. -/
theorem cubic_eval (A : Matrix n) (rs cs : List (Fin n)) (hc : cs.Nodup)
    (hlen : cs.length = rs.length + 3) (t z : Fin n → Int) (X Y : GI) :
    GI.real 6 * poly A (line t z X Y) rs cs =
      cubicGI (tri A rs cs t t t) (tri A rs cs t t z)
        (tri A rs cs t z z) (tri A rs cs z z z) X Y := by
  rw [poly_three A _ rs cs hc hlen]
  simp only [line_triplet, sum_plus, sum_factor, cast_real_sum]
  let T := tri A rs cs
  change X*X*X*GI.real (T t t t) + X*X*Y*GI.real (T t t z) +
    X*X*Y*GI.real (T t z t) + X*X*Y*GI.real (T z t t) +
    X*Y*Y*GI.real (T t z z) + X*Y*Y*GI.real (T z t z) +
    X*Y*Y*GI.real (T z z t) + Y*Y*Y*GI.real (T z z z) = _
  unfold T cubicGI
  rw [← tri_rot A rs cs t t z hc, tri_swap A rs cs t z t,
      tri_rot A rs cs z z t hc, tri_flip A rs cs z t z hc]
  simp only [show (3 : Int) = 1+1+1 from rfl, Int.add_mul, Int.one_mul,
    GI.real_add, GI.add_mul, GI.mul_add, GI.mul_assoc, GI.mul_left_comm, GI.mul_comm, GI.add_assoc]

end Minc.Stable
