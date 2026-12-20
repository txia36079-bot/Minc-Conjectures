import Slice
namespace Minc.Hessian
open Graph
variable {n : Nat}
private theorem sb_scale (l : List (Fin n)) (f : Vec n) (a : Int) :
    a * sum l f = sum l (fun i => a * f i) := by
  induction l with
  | nil => simp [sum]
  | cons i l ih =>
    simp only [sum, List.map_cons, List.sum_cons, Int.mul_add] at *
    rw [ih]

private theorem sb_cast (l : List (Fin n)) (f : Fin n → Nat) :
    ((l.map f).sum : Int) = sum l (fun i => (f i : Int)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [sum, List.map_cons, List.sum_cons, Int.natCast_add] at *
    rw [ih]

private theorem sb_exchange (l m : List (Fin n)) (F : Fin n → Fin n → Int) :
    sum l (fun i => sum m (F i)) = sum m (fun j => sum l (fun i => F i j)) := by
  have add (f g : Vec n) : sum m (fun i => f i + g i) = sum m f + sum m g := by
    induction m with
    | nil => rfl
    | cons a m ih =>
      simp only [sum, List.map_cons, List.sum_cons] at *
      omega
  induction l with
  | nil =>
    clear add
    induction m with
    | nil => rfl
    | cons i m ih => simpa [sum] using ih
  | cons i l ih =>
    change sum m (F i) + sum l (fun x => sum m (F x)) =
      sum m (fun j => F i j + sum l (fun x => F x j))
    rw [add, ih]

private theorem sb_erase (l : List (Fin n)) (i : Fin n) (f : Vec n) (z : f i = 0) :
    sum l f = sum (l.erase i) f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases e : x = i
    · subst x
      simp [sum,z]
    · rw [List.erase_cons_tail (by simpa using e)]
      simp only [sum,List.map_cons,List.sum_cons] at *
      rw [ih]

variable (A : Matrix n) (rs cs : List (Fin n)) (r : Fin n)

/-- Expand an off-diagonal coefficient along the first remaining row. -/
private theorem sb_weight (hc : cs.Nodup) (i j : Fin n) (ne : i ≠ j) :
    weight A (r :: rs) cs i j =
    ((cs.erase i).map fun k => A r k * weight A rs (cs.erase i) k j).sum := by
  rw [weight, if_neg ne, expand]
  refine (Laplace.mask _ (hc.erase i) j _).trans ?_
  unfold Laplace.sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  by_cases e : k = j
  · subst k
    simp
  rw [if_neg e, weight, if_neg e, List.erase_comm j k]

theorem act_form (hc : cs.Nodup) (i : Fin n) (y : Vec n) :
    act cs (scaled A rs cs r) y i = (A r i : Int) *
      form A rs (cs.erase i) (fun j => (A r j : Int)) (fun j => (A r j : Int)*y j) := by
  let F := fun k j => (A r k : Int) * ((A r j : Int) * y j) * weight A rs (cs.erase i) k j
  rw [act_sum, sb_erase cs i _ (by simp [scaled])]
  change _ = (A r i : Int) * sum (cs.erase i) (fun k => sum (cs.erase i) (F k))
  rw [sb_exchange _ _ F, sb_scale]
  unfold sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have ne : i ≠ j := fun e => hc.not_mem_erase (e ▸ hj)
  rw [scaled, sb_weight A rs cs r hc i j ne, sb_cast, Int.mul_comm _ (y j),
    sb_scale, sb_scale]
  change _ = (A r i : Int) * sum (cs.erase i) (fun k => F k j)
  rw [sb_scale]
  apply congrArg (sum _)
  funext k
  simp only [F, Int.natCast_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

theorem degree_form (hc : cs.Nodup) (i : Fin n) :
    degree cs (scaled A rs cs r) i = (A r i : Int) *
      form A rs (cs.erase i) (fun j => (A r j : Int)) (fun j => (A r j : Int)) := by
  have h := act_form A rs cs r hc i (fun _ => 1)
  rw [act_sum] at h
  simpa only [degree, Int.mul_one] using h

/-- The local reverse Cauchy estimate on every column deletion supplies
the slice hypothesis of Graph.transfer after scaling by the deleted row. -/
theorem slice_bound (hc : cs.Nodup)
    (h : ∀ i ∈ cs, ∀ z,
      let a := fun j => (A r j : Int)
      let F := form A rs (cs.erase i)
      F a a * F z z ≤ F a z * F a z)
    (y : Vec n) (i : Fin n) (hi : i ∈ cs) :
    degree cs (scaled A rs cs r) i * slice A rs cs r y i ≤
      act cs (scaled A rs cs r) y i * act cs (scaled A rs cs r) y i := by
  rw [degree_form A rs cs r hc, act_form A rs cs r hc, slice]
  have p := Int.ofNat_nonneg (A r i)
  have t := Int.mul_le_mul_of_nonneg_left (h i hi (fun j => (A r j : Int) * y j))
    (Int.mul_nonneg p p)
  simpa only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] using t

end Minc.Hessian
