import Hessian
import GaussianLaws

namespace Minc.Stable
variable {n : Nat}

namespace DegreeSum

theorem sum_zero (cs : List (Fin n)) : GI.sum cs (fun _ => 0) = 0 := by
  induction cs with
  | nil => rfl
  | cons a cs ih => exact (GI.zero_add _).trans ih

theorem sum_plus (cs : List (Fin n)) (f g : Fin n → GI) :
    GI.sum cs (fun i => f i + g i) = GI.sum cs f + GI.sum cs g := by
  induction cs with
  | nil => exact (GI.zero_add _).symm
  | cons a cs ih =>
    change f a + g a + GI.sum cs (fun i => f i + g i) =
      f a + GI.sum cs f + (g a + GI.sum cs g)
    rw [ih, GI.add_assoc, GI.add_assoc (f a) (GI.sum cs f), GI.add_left_comm (g a)]

theorem sum_factor (cs : List (Fin n)) (f : Fin n → GI) (a : GI) :
    GI.sum cs (fun i => a * f i) = a * GI.sum cs f := by
  induction cs with
  | nil => exact (GI.mul_zero _).symm
  | cons i cs ih =>
    change a * f i + GI.sum cs (fun i => a * f i) = a * (f i + GI.sum cs f)
    rw [ih, GI.mul_add]

theorem sum_flip (xs ys : List (Fin n)) (f : Fin n → Fin n → GI) :
    GI.sum xs (fun i => GI.sum ys (f i)) =
    GI.sum ys (fun j => GI.sum xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (sum_zero ys).symm
  | cons i xs ih =>
    change GI.sum ys (f i) + GI.sum xs (fun i => GI.sum ys (f i)) =
      GI.sum ys (fun j => f i j + GI.sum xs (fun i => f i j))
    rw [sum_plus, ih]

private theorem sum_cast (cs : List (Fin n)) (f : Fin n → Nat) :
    GI.real ((cs.map f).sum : Int) = GI.sum cs (fun i => GI.real (f i)) := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    rw [List.map_cons, List.sum_cons, Int.natCast_add, GI.real_add, ih]
    rfl

theorem sum_on (xs : List (Fin n)) (f g : Fin n → GI) (h : ∀ i ∈ xs, f i = g i) :
    GI.sum xs f = GI.sum xs g := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    change f c + GI.sum cs f = g c + GI.sum cs g
    rw [h c (by simp), ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem mask (cs : List (Fin n)) (hc : cs.Nodup) (l : Fin n) (f : Fin n → GI) :
    GI.sum (cs.erase l) f = GI.sum cs (fun i => if l = i then 0 else f i) := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    obtain ⟨hn, nd⟩ := List.nodup_cons.mp hc
    change _ = (if l = a then 0 else f a) + GI.sum cs (fun i => if l = i then 0 else f i)
    by_cases e : l = a
    · subst a
      rw [List.erase_cons_head, if_pos rfl, GI.zero_add, ← ih nd, List.erase_of_not_mem hn]
    rw [List.erase_cons_tail (by simpa using Ne.symm e), if_neg e, ← ih nd]
    rfl

private theorem mask_two (cs : List (Fin n)) (hc : cs.Nodup) (l : Fin n) (f : Fin n → Fin n → GI) :
    GI.sum (cs.erase l) (fun i => GI.sum (cs.erase l) (f i)) =
    GI.sum cs (fun i => GI.sum cs (fun j => if l = i then 0 else if l = j then 0 else f i j)) := by
  rw [mask cs hc l]
  congr 1
  funext i
  by_cases e : l = i
  · simp only [e, if_true, sum_zero]
  · simp only [e, if_false, mask cs hc l]

end DegreeSum
open DegreeSum

/-- With two columns free, every unordered pair occurs twice in the Hessian. -/
theorem poly_two (A : Matrix n) (z : Fin n → GI) (rs cs : List (Fin n))
    (hc : cs.Nodup) (hlen : cs.length = rs.length + 2) :
    GI.real 2 * poly A z rs cs =
      GI.sum cs (fun i => GI.sum cs (fun j => z i * z j * GI.real (Hessian.weight A rs cs i j))) := by
  induction rs generalizing cs with
  | nil =>
    obtain _ | ⟨i, _ | ⟨j, _ | ⟨l,cs⟩⟩⟩ := cs <;> simp at hlen
    have h : i ≠ j := by simpa using hc
    have two : GI.real 2 = 1 + 1 := rfl
    simp [GI.sum, Hessian.weight, poly, expand, h, Ne.symm h, two, GI.add_mul,
      GI.mul_comm (z j) (z i)]
  | cons r rs ih =>
    let f := fun l i j => GI.real (A r l) *
      (if l = i then 0 else if l = j then 0 else
        z i * z j * GI.real (Hessian.weight A rs (cs.erase l) i j))
    have step : GI.real 2 * poly A z (r :: rs) cs =
        GI.sum cs (fun l => GI.sum cs (fun i => GI.sum cs (f l i))) := by
      rw [poly, ← sum_factor]
      apply sum_on
      intro l hl
      rw [GI.mul_left_comm, ih (cs.erase l) (hc.erase l)
        (by rw [List.length_erase_of_mem hl, hlen]; simp),
        mask_two cs hc l (fun i j => z i * z j * GI.real (Hessian.weight A rs (cs.erase l) i j))]
      simp only [f, sum_factor]
    rw [step, sum_flip cs cs (fun l i => GI.sum cs (f l i))]
    congr 1
    funext i
    rw [sum_flip cs cs (fun l j => f l i j)]
    congr 1
    funext j
    rw [Hessian.step_mask A rs cs hc r i j, sum_cast, ← sum_factor]
    congr 1
    funext l
    unfold f
    by_cases hi : l = i
    · simp [hi]
    by_cases hj : l = j
    · simp [hj]
    simp only [hi, hj, if_false, Int.natCast_mul, GI.real_mul, GI.mul_left_comm]

end Minc.Stable
