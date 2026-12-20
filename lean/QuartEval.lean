import PolarFour
import QuarticGI

namespace Minc.Stable
open DegreeSum
variable {n : Nat}

private theorem cubic_add (a b c d f g h i : Int) (X Y : GI) :
    cubicGI a b c d X Y + cubicGI f g h i X Y =
    cubicGI (a+f) (b+g) (c+h) (d+i) X Y := by
  simp only [cubicGI,Int.mul_add,GI.real_add,GI.add_mul,GI.add_assoc,GI.add_comm,GI.add_left_comm]

private theorem cubic_mul (p a b c d : Int) (X Y : GI) :
    GI.real p * cubicGI a b c d X Y = cubicGI (p*a) (p*b) (p*c) (p*d) X Y := by
  simp only [cubicGI,GI.real_mul,GI.mul_add,GI.mul_assoc,GI.mul_comm,GI.mul_left_comm]

private theorem cubic_sum (l : List (Fin n)) (p a b c d : Fin n → Int) (X Y : GI) :
    GI.sum l (fun i => GI.real (p i) * cubicGI (a i) (b i) (c i) (d i) X Y) =
    cubicGI (l.map fun i => p i*a i).sum (l.map fun i => p i*b i).sum
      (l.map fun i => p i*c i).sum (l.map fun i => p i*d i).sum X Y := by
  induction l with
  | nil => simp [GI.sum,cubicGI,GI.real_zero,GI.zero_mul,GI.zero_add]
  | cons i l ih =>
    change GI.real (p i) * cubicGI (a i) (b i) (c i) (d i) X Y + GI.sum l _ = _
    rw [ih,cubic_mul,cubic_add]
    simp only [List.map_cons,List.sum_cons]

theorem quart_eval (A : Matrix n) (rs cs : List (Fin n)) (hc : cs.Nodup)
    (hlen : cs.length = rs.length + 4) (t z : Fin n → Int) (X Y : GI) :
    let Q := quart A rs cs
    GI.real 24 * poly A (line t z X Y) rs cs =
      quarticGI (Q t t t t) (Q t t t z) (Q t t z z) (Q t z z z) (Q z z z z) X Y := by
  intro Q
  let T := fun i => tri A rs (cs.erase i)
  let f := fun i => cubicGI (T i t t t) (T i t t z) (T i t z z) (T i z z z) X Y
  have eq : GI.real 24 * poly A (line t z X Y) rs cs =
      GI.sum cs (fun i => X*(GI.real (t i)*f i) + Y*(GI.real (z i)*f i)) := by
    rw [show GI.real 24 = GI.real 6 * GI.real (4:Nat) from rfl, GI.mul_assoc,
      euler_degree A _ rs cs hc 4 hlen, ← sum_factor]
    apply sum_on
    intro i hi
    have len : (cs.erase i).length = rs.length+3 := by
      rw [List.length_erase_of_mem hi]; omega
    rw [GI.mul_left_comm, cubic_eval A _ _ (hc.erase i) len t z X Y]
    simp only [line,GI.add_mul,GI.mul_assoc,GI.mul_comm,GI.mul_left_comm,f,T]
  rw [eq,sum_plus,sum_factor,sum_factor]
  unfold f T
  rw [cubic_sum,cubic_sum]
  change X * cubicGI (Q t t t t) (Q t t t z) (Q t t z z) (Q t z z z) X Y +
    Y * cubicGI (Q z t t t) (Q z t t z) (Q z t z z) (Q z z z z) X Y = _
  unfold Q
  rw [quart_flip A rs cs z t t t hc,quart_middle A rs cs t z t t hc,
    quart_swap A rs cs t t z t,quart_flip A rs cs z t t z hc,
    quart_middle A rs cs t z t z hc,quart_flip A rs cs z t z z hc]
  rfl
end Minc.Stable
