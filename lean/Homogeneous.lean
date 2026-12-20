import GaussianLaws
import Model

namespace Minc.Stable
variable {n : Nat}

private theorem sum_scale (l : List (Fin n)) (f g : Fin n → GI) (c : GI)
    (h : ∀ j ∈ l, f j = c * g j) : GI.sum l f = c * GI.sum l g := by
  induction l with
  | nil => exact (GI.mul_zero c).symm
  | cons j l ih =>
    change f j + GI.sum l f = c * (g j + GI.sum l g)
    rw [GI.mul_add,h j (by simp),ih (fun i hi => h i (by simp [hi]))]

private theorem base_scale (A : Matrix n) (z : Fin n → GI) (cs : List (Fin n)) (c : Int) :
    poly A (fun j => GI.real c * z j) [] cs = GI.real (c^cs.length) * poly A z [] cs := by
  induction cs with
  | nil =>
    rw [List.length_nil,Int.pow_zero]
    exact (GI.one_mul 1).symm
  | cons j cs ih =>
    change (GI.real c * z j) * poly A (fun i => GI.real c * z i) [] cs =
      GI.real (c^cs.length.succ) * (z j * poly A z [] cs)
    rw [ih,Int.pow_succ,GI.real_mul]
    simp only [GI.mul_assoc,GI.mul_left_comm,GI.mul_comm]

/-- Each row removes one column variable, so the degree is the number of
columns left unmatched. No distinctness of the input lists is needed. -/
theorem poly_scale (A : Matrix n) (z : Fin n → GI) (rs cs : List (Fin n)) (c : Int)
    (hlen : rs.length ≤ cs.length) :
    poly A (fun j => GI.real c * z j) rs cs =
      GI.real (c^(cs.length-rs.length)) * poly A z rs cs := by
  induction rs generalizing cs with
  | nil => exact base_scale A z cs c
  | cons r rs ih =>
    rw [poly,poly]
    apply sum_scale
    intro j hj
    rw [List.length_cons] at hlen
    have len : (cs.erase j).length = cs.length - 1 := List.length_erase_of_mem hj
    rw [ih (cs.erase j) (by omega),len,List.length_cons,
      show cs.length - 1 - rs.length = cs.length - (rs.length + 1) by omega,
      GI.mul_left_comm]

theorem poly_base_ne (A : Matrix n) (z : Fin n → GI) (cs : List (Fin n))
    (hz : ∀ j ∈ cs, 0 < (z j).im) : poly A z [] cs ≠ 0 := by
  induction cs with
  | nil => exact (by decide : (1 : GI) ≠ 0)
  | cons j cs ih =>
    change z j * poly A z [] cs ≠ 0
    refine GI.mul_ne_zero ?_ (ih (fun i hi => hz i (by simp [hi])))
    intro e
    have pos := hz j (by simp)
    rw [e] at pos
    exact (by decide : ¬0 < (0 : GI).im) pos

end Minc.Stable
