import GridExpansion
import PolarThree
namespace Minc
open Grid Variation Stable
variable {n : Nat} (A : Matrix n) (U V : List (Fin n))
  (rs cs : List (Fin n)) (x y : Fin n → Int)

def slot : Int := sum cs fun i => x i * (expand A rs (cs.erase i):Int)

theorem form_slot (hc : cs.Nodup) :
    Hessian.form A rs cs x y = sum cs fun i => x i * slot A rs (cs.erase i) y := by
  unfold slot
  simp only [Variation.mul]
  unfold Hessian.form sum
  congr 2
  funext i
  have m := Variation.mask cs hc i (fun j =>
    x i * (y j * (expand A rs ((cs.erase i).erase j):Int)))
  unfold sum at m
  rw [m]
  congr 2
  funext j
  by_cases eq : i = j
  · subst j; simp
  simp [Hessian.weight,eq,Ne.symm eq,Int.mul_assoc]

theorem Grid.Taylor.scale {m : Nat} {F D : Field} (h : Taylor m F D) (x : Int) :
    Taylor m (fun N t => x*F N t) (fun N t => x*D N t) := by
  simpa only [Nat.zero_add,Int.zero_mul,Int.zero_add] using (Taylor.const x).mul h

theorem slot_taylor (hr : rs.Nodup) (hc : cs.Nodup) :
    Taylor rs.length (fun N t => slot (meanPath A U V N t) rs cs x)
      (fun N t => sum rs fun i => Hessian.form (meanPath A U V N t) (rs.erase i) cs x
        (pathDelta A U V i)) := by
  have eq (B : Matrix n) (D : Fin n → Fin n → Int) :
      (sum rs fun i => Hessian.form B (rs.erase i) cs x (D i)) =
      sum cs fun j => x j * variation B D rs (cs.erase j) := by
    simp only [form_slot _ _ _ _ _ hc]
    rw [Variation.exchange]
    congr 1
    funext j
    exact (Variation.mul rs (fun i => slot B (rs.erase i) (cs.erase j) (D i)) (x j)).symm
  simp only [eq]
  exact Taylor.sum cs (fun j N t => x j*(expand (meanPath A U V N t) rs (cs.erase j):Int))
    (fun j N t => x j*variation (meanPath A U V N t) (pathDelta A U V) rs (cs.erase j))
    (fun j _ => (meanPath_expansion A U V rs _ hr (hc.erase j)).scale (x j))

theorem form_taylor (hr : rs.Nodup) (hc : cs.Nodup) :
    Taylor rs.length (fun N t => Hessian.form (meanPath A U V N t) rs cs x y)
      (fun N t => sum rs fun i => tri (meanPath A U V N t) (rs.erase i) cs x y
        (pathDelta A U V i)) := by
  have eq (B : Matrix n) (D : Fin n → Fin n → Int) :
      (sum rs fun i => tri B (rs.erase i) cs x y (D i)) =
      sum cs fun j => x j * sum rs fun i => Hessian.form B (rs.erase i) (cs.erase j) y (D i) := by
    simp only [Variation.mul,tri_form]
    exact Variation.exchange rs cs (fun i j => x j * Hessian.form B (rs.erase i) (cs.erase j) y (D i))
  simp only [eq,form_slot _ rs cs x y hc]
  exact Taylor.sum cs (fun j N t => x j*slot (meanPath A U V N t) rs (cs.erase j) y)
    (fun j N t => x j*sum rs fun i => Hessian.form (meanPath A U V N t) (rs.erase i)
      (cs.erase j) y (pathDelta A U V i))
    (fun j _ => (slot_taylor A U V rs _ y hr (hc.erase j)).scale (x j))
end Minc
