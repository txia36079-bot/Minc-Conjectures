import GaussianLaws
import Model

namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (z z' : Fin n → GI)

private theorem sum_congr_at (cs : List (Fin n)) (f g : Fin n → GI)
    (h : ∀ c ∈ cs, f c = g c) : GI.sum cs f = GI.sum cs g := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change f c + GI.sum cs f = g c + GI.sum cs g
    rw [h c (by simp), ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

/-- Values outside the remaining columns are immaterial. -/
theorem poly_local (rs cs : List (Fin n)) (eq : ∀ i ∈ cs, z' i = z i) :
    poly A z' rs cs = poly A z rs cs := by
  induction rs generalizing cs with
  | nil =>
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      change z' c * poly A z' [] cs = z c * poly A z [] cs
      rw [eq c (by simp), ih (fun i hi => eq i (List.mem_cons_of_mem _ hi))]
  | cons r rs ih =>
    rw [poly, poly]
    apply sum_congr_at
    intro c _
    rw [ih (cs.erase c) (fun i hi => eq i (List.mem_of_mem_erase hi))]

private theorem sum_affine (cs : List (Fin n)) (j : Fin n) (hc : cs.Nodup)
    (f f' g : Fin n → GI) (d : GI) (at_j : f' j = f j)
    (away : ∀ i ∈ cs, i ≠ j → f' i = f i + d * g i) :
    GI.sum cs f' = GI.sum cs f + d * GI.sum (cs.erase j) g := by
  induction cs with
  | nil =>
    change (0 : GI) = 0 + d * 0
    rw [GI.mul_zero, GI.zero_add]
  | cons c cs ih =>
    have nd := List.nodup_cons.mp hc
    have tail := ih nd.2 (fun i hi => away i (List.mem_cons_of_mem _ hi))
    change f' c + GI.sum cs f' = f c + GI.sum cs f + d * GI.sum ((c :: cs).erase j) g
    by_cases e : c = j
    · subst c
      rw [List.erase_of_not_mem nd.1] at tail
      rw [List.erase_cons_head, at_j, tail, GI.add_assoc]
    rw [List.erase_cons_tail (by simpa using e), away c (by simp) e, tail]
    change f c + d * g c + (GI.sum cs f + d * GI.sum (cs.erase j) g) =
      f c + GI.sum cs f + d * (g c + GI.sum (cs.erase j) g)
    rw [GI.mul_add, GI.add_assoc, GI.add_assoc (f c) (GI.sum cs f), GI.add_left_comm (d * g c)]

/-- The coefficient of zⱼ is exactly the polynomial with column j deleted. -/
theorem poly_update (rs cs : List (Fin n)) (j : Fin n) (hc : cs.Nodup)
    (hj : j ∈ cs) (eq : ∀ i, i ≠ j → z' i = z i) :
    poly A z' rs cs = poly A z rs cs + (z' j - z j) * poly A z rs (cs.erase j) := by
  induction rs generalizing cs with
  | nil =>
    induction cs with
    | nil => contradiction
    | cons c cs ih =>
      have nd := List.nodup_cons.mp hc
      change z' c * poly A z' [] cs =
        z c * poly A z [] cs + (z' j - z j) * poly A z [] ((c :: cs).erase j)
      by_cases e : c = j
      · subst c
        have same := poly_local A z z' [] cs (fun i hi => eq i (fun e => nd.1 (e ▸ hi)))
        rw [same, List.erase_cons_head, ← GI.add_mul, GI.add_comm (z j), GI.sub_add_cancel]
      rw [eq c e, List.erase_cons_tail (by simpa using e),
        ih nd.2 ((List.mem_cons.mp hj).resolve_left (Ne.symm e)), GI.mul_add,
        GI.mul_left_comm (z c) (z' j - z j)]
      rfl
  | cons r rs ih =>
    rw [poly, poly, poly]
    apply sum_affine _ j hc
    · rw [poly_local A z z' rs (cs.erase j) (fun i hi => eq i
        (by intro e; subst i; exact hc.not_mem_erase hi))]
    · intro i _ ne
      rw [ih (cs.erase i) (hc.erase i) ((List.mem_erase_of_ne (Ne.symm ne)).mpr hj),
        List.erase_comm i j, GI.mul_add, GI.mul_left_comm (GI.real (A r i)) (z' j - z j)]

end Minc.Stable
