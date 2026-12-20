import PolarFour
import TriAlgebra

namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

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

theorem quart_add (x y z w v : Fin n → Int) :
    quart A rs cs (fun i => x i + y i) z w v =
      quart A rs cs x z w v + quart A rs cs y z w v := by
  simp only [quart, Int.add_mul, map_plus]

theorem quart_add₂ (x y z w v : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs x (fun i => y i + z i) w v =
      quart A rs cs x y w v + quart A rs cs x z w v := by
  rw [quart_flip A rs cs x (fun i => y i + z i) w v hc,
      quart_add A rs cs _ _ _ _ _,
      quart_flip A rs cs y x w v hc, quart_flip A rs cs z x w v hc]

theorem quart_add₃ (x y z w v : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs x y (fun i => z i + w i) v =
      quart A rs cs x y z v + quart A rs cs x y w v := by
  rw [quart_middle A rs cs x y (fun i => z i + w i) v hc,
      quart_add₂ A rs cs _ _ _ _ _ hc,
      quart_middle A rs cs x z y v hc, quart_middle A rs cs x w y v hc]

theorem quart_add₄ (x y z w v : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs x y z (fun i => w i + v i) =
      quart A rs cs x y z w + quart A rs cs x y z v := by
  rw [quart_swap A rs cs x y z (fun i => w i + v i),
      quart_add₃ A rs cs _ _ _ _ _ hc,
      quart_swap A rs cs x y w z, quart_swap A rs cs x y v z]

theorem quart_sub (x y z w v : Fin n → Int) :
    quart A rs cs (fun i => x i - y i) z w v =
      quart A rs cs x z w v - quart A rs cs y z w v := by
  simp only [quart, Int.sub_mul, map_minus]

theorem quart_sub₂ (x y z w v : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs x (fun i => y i - z i) w v =
      quart A rs cs x y w v - quart A rs cs x z w v := by
  rw [quart_flip A rs cs x (fun i => y i - z i) w v hc,
      quart_sub A rs cs _ _ _ _ _,
      quart_flip A rs cs y x w v hc, quart_flip A rs cs z x w v hc]

theorem quart_sub₃ (x y z w v : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs x y (fun i => z i - w i) v =
      quart A rs cs x y z v - quart A rs cs x y w v := by
  rw [quart_middle A rs cs x y (fun i => z i - w i) v hc,
      quart_sub₂ A rs cs _ _ _ _ _ hc,
      quart_middle A rs cs x z y v hc, quart_middle A rs cs x w y v hc]

theorem quart_sub₄ (x y z w v : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs x y z (fun i => w i - v i) =
      quart A rs cs x y z w - quart A rs cs x y z v := by
  rw [quart_swap A rs cs x y z (fun i => w i - v i),
      quart_sub₃ A rs cs _ _ _ _ _ hc,
      quart_swap A rs cs x y w z, quart_swap A rs cs x y v z]

theorem quart_scale (a : Int) (x y z w : Fin n → Int) :
    quart A rs cs (fun i => a * x i) y z w =
      a * quart A rs cs x y z w := by
  simp only [quart, Int.mul_assoc, map_times]

theorem quart_scale₂ (a : Int) (x y z w : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs x (fun i => a * y i) z w =
      a * quart A rs cs x y z w := by
  rw [quart_flip A rs cs x (fun i => a * y i) z w hc,
      quart_scale A rs cs _ _ _ _ _,
      quart_flip A rs cs y x z w hc]

theorem quart_scale₃ (a : Int) (x y z w : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs x y (fun i => a * z i) w =
      a * quart A rs cs x y z w := by
  rw [quart_middle A rs cs x y (fun i => a * z i) w hc,
      quart_scale₂ A rs cs _ _ _ _ _ hc,
      quart_middle A rs cs x z y w hc]

theorem quart_scale₄ (a : Int) (x y z w : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs x y z (fun i => a * w i) =
      a * quart A rs cs x y z w := by
  rw [quart_swap A rs cs x y z (fun i => a * w i),
      quart_scale₃ A rs cs _ _ _ _ _ hc,
      quart_swap A rs cs x y w z]

theorem quart_homogeneous (a b c d : Int) (x y z w : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs (fun i => a*x i) (fun i => b*y i) (fun i => c*z i) (fun i => d*w i) =
      a*b*c*d * quart A rs cs x y z w := by
  rw [quart_scale, quart_scale₂ A rs cs _ _ _ _ _ hc, quart_scale₃ A rs cs _ _ _ _ _ hc,
      quart_scale₄ A rs cs _ _ _ _ _ hc]
  simp only [Int.mul_assoc]

end Minc.Stable

