import PolyTwo

namespace Minc.Stable
open DegreeSum
variable {n : Nat} (A : Matrix n) (z : Fin n → GI)

private theorem base_euler (cs : List (Fin n)) (hc : cs.Nodup) :
    GI.real cs.length * poly A z [] cs =
    GI.sum cs (fun i => z i * poly A z [] (cs.erase i)) := by
  induction cs with
  | nil => simp [GI.sum]
  | cons c cs ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp hc
    rw [List.length_cons, Int.natCast_add, Int.natCast_one, GI.real_add, GI.add_comm,
      GI.add_mul, GI.real_one, GI.one_mul]
    change z c * poly A z [] cs + GI.real cs.length * (z c * poly A z [] cs) =
      z c * poly A z [] ((c :: cs).erase c) + GI.sum cs (fun i => z i * poly A z [] ((c :: cs).erase i))
    rw [List.erase_cons_head, GI.mul_left_comm, ih nd, ← sum_factor]
    congr 1
    apply sum_on
    intro i hi
    have ne : c ≠ i := by intro e; subst i; exact h hi
    rw [List.erase_cons_tail (by simpa using ne), GI.mul_left_comm]
    rfl

private theorem exchange_pair (cs : List (Fin n)) (hc : cs.Nodup) (f : Fin n → Fin n → GI) :
    GI.sum cs (fun i => GI.sum (cs.erase i) (f i)) =
    GI.sum cs (fun j => GI.sum (cs.erase j) (fun i => f i j)) := by
  simp only [mask cs hc]
  rw [sum_flip cs cs (fun i j => if i = j then 0 else f i j)]
  congr 1
  funext j
  congr 1
  funext i
  by_cases e : i = j
  · subst i; rfl
  · simp [e, Ne.symm e]

/-- Every unmatched column can be distinguished once. -/
theorem euler_degree (rs cs : List (Fin n)) (hc : cs.Nodup) (d : Nat)
    (hlen : cs.length = rs.length + d) :
    GI.real d * poly A z rs cs = GI.sum cs (fun i => z i * poly A z rs (cs.erase i)) := by
  induction rs generalizing cs with
  | nil =>
    simp only [List.length_nil, Nat.zero_add] at hlen
    rw [← hlen]
    exact base_euler A z cs hc
  | cons r rs ih =>
    let f := fun i j => GI.real (A r i) * (z j * poly A z rs ((cs.erase i).erase j))
    refine Eq.trans ?_ ((exchange_pair cs hc f).trans ?_)
    · rw [poly, ← sum_factor]
      apply sum_on
      intro i hi
      rw [GI.mul_left_comm, ih _ (hc.erase i)
        (by rw [List.length_erase_of_mem hi, hlen, List.length_cons]; omega)]
      exact (sum_factor _ _ _).symm
    · apply sum_on
      intro j _
      rw [poly, ← sum_factor]
      congr 1
      funext i
      unfold f
      rw [List.erase_comm i j, GI.mul_left_comm]

theorem euler (rs cs : List (Fin n)) (hc : cs.Nodup) (hlen : cs.length = rs.length + 3) :
    GI.real 3 * poly A z rs cs = GI.sum cs (fun i => z i * poly A z rs (cs.erase i)) :=
  euler_degree A z rs cs hc 3 hlen

/-- Each unordered triple contributes all six possible orderings. -/
theorem poly_three (rs cs : List (Fin n)) (hc : cs.Nodup) (hlen : cs.length = rs.length + 3) :
    GI.real 6 * poly A z rs cs =
      GI.sum cs (fun i => GI.sum (cs.erase i) (fun j => GI.sum (cs.erase i)
        (fun k => z i * z j * z k * GI.real (Hessian.weight A rs (cs.erase i) j k)))) := by
  rw [show GI.real 6 = GI.real 2 * GI.real 3 from rfl, GI.mul_assoc, euler A z rs cs hc hlen,
    ← sum_factor]
  apply sum_on
  intro i hi
  rw [GI.mul_left_comm, poly_two A z rs (cs.erase i) (hc.erase i)
    (by rw [List.length_erase_of_mem hi, hlen]; omega), ← sum_factor]
  congr 1
  funext j
  rw [← sum_factor]
  simp only [GI.mul_assoc]

end Minc.Stable
