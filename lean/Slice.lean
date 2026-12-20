import Transfer
import Hessian

namespace Minc.Hessian
open Graph
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n)) (r : Fin n)

def scaled (i j : Fin n) : Int :=
  (A r i : Int) * A r j * weight A (r :: rs) cs i j

def slice (y : Fin n → Int) (i : Fin n) : Int :=
  (A r i : Int) * form A rs (cs.erase i)
    (fun j => (A r j : Int) * y j) (fun j => (A r j : Int) * y j)

theorem scaled_symm (i j : Fin n) : scaled A rs cs r i j = scaled A rs cs r j i := by
  unfold scaled
  rw [symm A _ _ i j, Int.mul_comm (A r i : Int)]

theorem scaled_nonneg (i j : Fin n) : 0 ≤ scaled A rs cs r i j :=
  Int.mul_nonneg (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)) (Int.ofNat_nonneg _)

theorem scaled_pos (hlen : cs.length = (r :: rs).length + 2)
    (ha : ∀ u ∈ r :: rs, ∀ c ∈ cs, 0 < A u c)
    (i : Fin n) (hi : i ∈ cs) (j : Fin n) (hj : j ∈ cs) (hne : i ≠ j) :
    0 < scaled A rs cs r i j :=
  Int.mul_pos (Int.mul_pos (Int.ofNat_pos.mpr (ha r (by simp) i hi))
    (Int.ofNat_pos.mpr (ha r (by simp) j hj)))
    (Int.ofNat_pos.mpr (offdiag A _ cs hlen ha hi hj hne))

theorem act_sum (W : Graph.Weights n) (x : Graph.Vec n) (i : Fin n) :
    Graph.act cs W x i = Graph.sum cs (fun j => W i j * x j) := by
  induction cs with
  | nil => simp [act, degree, lap, sum]
  | cons c cs ih =>
    simp only [act, degree, lap, sum, List.map_cons, List.sum_cons, Int.add_mul, Int.mul_sub] at *
    omega
private theorem slice_add (l : List (Fin n)) (f g : Fin n → Int) :
    sum l (fun i => f i + g i) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sum, List.map_cons, List.sum_cons] at *
    omega

private theorem slice_scale (l : List (Fin n)) (f : Fin n → Int) (a : Int) :
    sum l (fun i => a * f i) = a * sum l f := by
  induction l with
  | nil => simp [sum]
  | cons i l ih =>
    simp only [sum, List.map_cons, List.sum_cons, Int.mul_add] at *
    rw [ih]

private theorem slice_exchange (l m : List (Fin n)) (F : Fin n → Fin n → Int) :
    sum l (fun i => sum m (F i)) = sum m (fun j => sum l (fun i => F i j)) := by
  induction l with
  | nil =>
    induction m with
    | nil => rfl
    | cons i m ih => simpa [sum] using ih
  | cons i l ih =>
    change sum m (F i) + sum l (fun x => sum m (F x)) =
      sum m (fun j => F i j + sum l (fun x => F x j))
    rw [slice_add, ih]

private theorem cast_sum (f : Fin n → Nat) :
    ((cs.map f).sum : Int) = sum cs (fun i => (f i : Int)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [sum, List.map_cons, List.sum_cons, Int.natCast_add] at *
    rw [ih]

private theorem erase_mask (hc : cs.Nodup) (l : Fin n) (f : Vec n) :
    sum (cs.erase l) f = sum cs (fun i => if l = i then 0 else f i) := by
  rw [hc.erase_eq_filter]
  clear hc
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : l = c
    · subst l
      simpa [sum] using ih
    · simp [sum, h, Ne.symm h] at *
      exact ih

private theorem mask2 (hc : cs.Nodup) (l : Fin n) (f : Weights n) :
    sum (cs.erase l) (fun i => sum (cs.erase l) (f i)) =
    sum cs (fun i => sum cs (fun j => if l = i then 0 else if l = j then 0 else f i j)) := by
  rw [erase_mask cs hc l]
  congr 1
  funext i
  by_cases e : l = i
  · simp only [e, if_true]
    clear hc
    induction cs with
    | nil => rfl
    | cons a cs ih =>
      simp only [sum, List.map_cons, List.sum_cons, Int.zero_add] at *
      exact ih
  · simp only [e, if_false, erase_mask cs hc l]

theorem scaled_form (x y : Vec n) :
    sum cs (fun i => x i * act cs (scaled A rs cs r) y i) =
    form A (r :: rs) cs (fun i => (A r i : Int) * x i) (fun i => (A r i : Int) * y i) := by
  unfold form
  change sum cs _ = sum cs (fun i => sum cs (fun j =>
    ((A r i : Int) * x i) * ((A r j : Int) * y j) * weight A (r :: rs) cs i j))
  congr 1
  funext i
  rw [act_sum, ← slice_scale]
  congr 1
  funext j
  unfold scaled
  ac_rfl

theorem step_form (hc : cs.Nodup) (x y : Vec n) :
    form A (r :: rs) cs x y = sum cs (fun l => (A r l : Int) * form A rs (cs.erase l) x y) := by
  let f := fun l i j => (A r l : Int) *
    (if l = i then 0 else if l = j then 0 else x i * y j * (weight A rs (cs.erase l) i j : Int))
  have localEq (l : Fin n) : (A r l : Int) * form A rs (cs.erase l) x y =
      sum cs (fun i => sum cs (f l i)) := by
    change (A r l : Int) * sum (cs.erase l) (fun i => sum (cs.erase l)
      (fun j => x i * y j * (weight A rs (cs.erase l) i j : Int))) = _
    rw [mask2 cs hc l (fun i j => x i * y j * (weight A rs (cs.erase l) i j : Int))]
    simp only [f, slice_scale]
  simp only [localEq]
  rw [slice_exchange cs cs (fun l i => sum cs (f l i))]
  change sum cs (fun i => sum cs (fun j => x i * y j * (weight A (r :: rs) cs i j : Int))) = _
  congr 1
  funext i
  rw [slice_exchange cs cs (fun l j => f l i j)]
  congr 1
  funext j
  rw [step_mask A rs cs hc r i j, cast_sum, ← slice_scale]
  congr 1
  funext l
  unfold f
  by_cases hi : l = i
  · simp [hi]
  by_cases hj : l = j
  · simp [hj]
  simp only [hi, hj, if_false, Int.natCast_mul]
  ac_rfl

theorem decomp (hc : cs.Nodup) (y : Vec n) :
    sum cs (slice A rs cs r y) = sum cs (fun i => y i * act cs (scaled A rs cs r) y i) := by
  rw [scaled_form, step_form A rs cs r hc]
  rfl

private theorem sum_ge_term (f : Vec n) (hn : ∀ j, 0 ≤ f j) (j : Fin n) (hj : j ∈ cs) :
    f j ≤ sum cs f := by
  have nn (l : List (Fin n)) : 0 ≤ sum l f := by
    induction l with
    | nil => exact Int.le_refl _
    | cons a l ih => exact Int.add_nonneg (hn a) ih
  induction cs with
  | nil => contradiction
  | cons a cs ih =>
    change f j ≤ f a + sum cs f
    rcases List.mem_cons.mp hj with h|h
    · subst a
      have := nn cs
      omega
    · have := hn a
      have := ih h
      omega

theorem scaled_degree (hc : cs.Nodup) (hlen : cs.length = (r :: rs).length + 2)
    (ha : ∀ u ∈ r :: rs, ∀ c ∈ cs, 0 < A u c)
    (i : Fin n) (hi : i ∈ cs) : 0 < degree cs (scaled A rs cs r) i := by
  have hne : cs.erase i ≠ [] := by
    intro h
    have hlen' := List.length_erase_of_mem hi
    rw [h, List.length_nil] at hlen'
    omega
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
  have hji : i ≠ j := by
    intro e
    subst j
    exact hc.not_mem_erase hj
  have hm := List.mem_of_mem_erase hj
  exact Int.lt_of_lt_of_le (scaled_pos A rs cs r hlen ha i hi j hm hji)
    (sum_ge_term cs _ (scaled_nonneg A rs cs r i) j hm)

theorem scaled_zero (x : Vec n) :
    sum cs (fun i => degree cs (scaled A rs cs r) i * x i) =
    form A (r :: rs) cs (fun i => (A r i : Int) * x i) (fun j => (A r j : Int)) := by
  have h := scaled_form A rs cs r x (fun _ => 1)
  simp only [act_sum, Int.mul_one] at h
  rw [← h]
  congr 1
  funext i
  exact Int.mul_comm _ _

end Minc.Hessian
