import PolarFour

namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

theorem quart_contract (r : Fin n) (y z w : Fin n → Int) (hc : cs.Nodup) :
    quart A rs cs (fun i => (A r i : Int)) y z w = tri A (r :: rs) cs y z w := by
  rw [quart_flip A rs cs _ _ _ _ hc, quart, tri_form A (r :: rs)]
  congr 2
  funext i
  rw [tri_contract A rs _ r z w (hc.erase i)]

def putRow (r : Fin n) (y : Fin n → Int) : Matrix n :=
  fun t => if t = r then fun j => (y j).toNat else A t

theorem poly_putRow (r : Fin n) (y : Fin n → Int) (v : Fin n → GI) (hr : r ∉ rs) :
    poly (putRow A r y) v rs cs = poly A v rs cs := by
  induction rs generalizing cs with
  | nil => rfl
  | cons t rs ih =>
    simp only [List.mem_cons, not_or] at hr
    have eq : putRow A r y t = A t := if_neg (Ne.symm hr.1)
    simp only [poly, eq, ih _ hr.2]

private theorem expand_putRow (r : Fin n) (y : Fin n → Int) (hr : r ∉ rs) :
    expand (putRow A r y) rs cs = expand A rs cs := by
  induction rs generalizing cs with
  | nil => rfl
  | cons t rs ih =>
    simp only [List.mem_cons, not_or] at hr
    have eq : putRow A r y t = A t := if_neg (Ne.symm hr.1)
    simp only [expand, eq, ih _ hr.2]

theorem tri_putRow (r : Fin n) (y x z w : Fin n → Int) (hr : r ∉ rs)
    (hy : ∀ j, 0 ≤ y j) (hc : cs.Nodup) :
    tri (putRow A r y) (r :: rs) cs x z w = quart A rs cs y x z w := by
  rw [← quart_contract _ rs cs r x z w hc]
  have eq : (fun i => (putRow A r y r i : Int)) = y := by
    funext i
    simp [putRow, Int.toNat_of_nonneg (hy i)]
  rw [eq]
  simp only [quart, tri, Hessian.weight, expand_putRow A rs _ r y hr]

end Minc.Stable
