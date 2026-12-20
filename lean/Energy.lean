import Graph

namespace Minc.Graph
variable {n : Nat}

private theorem energy_add (l : List (Fin n)) (f g : Fin n → Int) :
    sum l (fun i => f i + g i) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sum, List.map_cons, List.sum_cons] at *
    omega

private theorem energy_scale (l : List (Fin n)) (f : Fin n → Int) (a : Int) :
    sum l (fun i => a * f i) = a * sum l f := by
  induction l with
  | nil => simp [sum]
  | cons i l ih =>
    simp only [sum, List.map_cons, List.sum_cons, Int.mul_add] at *
    rw [ih]

private theorem energy_exchange (l m : List (Fin n)) (F : Fin n → Fin n → Int) :
    sum l (fun i => sum m (F i)) = sum m (fun j => sum l (fun i => F i j)) := by
  induction l with
  | nil =>
    induction m with
    | nil => rfl
    | cons i m ih => simpa [sum] using ih
  | cons i l ih =>
    change sum m (F i) + sum l (fun x => sum m (F x)) =
      sum m (fun j => F i j + sum l (fun x => F x j))
    rw [energy_add, ih]

private theorem energy_pos_sum (l : List (Fin n)) (f : Fin n → Int)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ sum l f := by
  induction l with
  | nil => exact Int.le_refl _
  | cons i l ih => exact Int.add_nonneg (hf i) ih

variable (l : List (Fin n)) (W : Fin n → Fin n → Int) (x y : Fin n → Int)

/-- Discrete integration by parts, counting both orientations of every edge. -/
theorem energy_identity (sym : ∀ i j, W i j = W j i) :
    2 * sum l (fun i => x i * lap l W y i) =
    sum l (fun i => sum l (fun j => W i j * ((x i - x j) * (y i - y j)))) := by
  let F := fun i j => x i * (W i j * (y i - y j))
  have pair (i j) : W i j * ((x i - x j) * (y i - y j)) = F i j + F j i := by
    unfold F
    rw [sym j i, ← Int.neg_sub (y i) (y j), Int.mul_neg, Int.mul_neg,
      Int.sub_mul, Int.mul_sub, Int.mul_left_comm (W i j) (x i),
      Int.mul_left_comm (W i j) (x j)]
    omega
  have e : sum l (fun i => x i * lap l W y i) = sum l (fun i => sum l (F i)) := by
    apply congrArg (sum l)
    funext i
    exact (energy_scale l (fun j => W i j * (y i - y j)) (x i)).symm
  rw [e]
  simp only [pair, energy_add]
  rw [← energy_exchange l l F]
  omega

theorem energy_symm (sym : ∀ i j, W i j = W j i) :
    sum l (fun i => x i * lap l W y i) = sum l (fun i => y i * lap l W x i) := by
  have e := energy_identity l W x y sym
  have f := energy_identity l W y x sym
  have flip (i j) : (x i - x j) * (y i - y j) = (y i - y j) * (x i - x j) :=
    Int.mul_comm _ _
  simp only [flip] at e
  omega

theorem energy_nonneg (sym : ∀ i j, W i j = W j i) (pos : ∀ i j, 0 ≤ W i j) :
    0 ≤ sum l (fun i => x i * lap l W x i) := by
  have sq (a : Int) : 0 ≤ a * a := by
    by_cases h : 0 ≤ a
    · exact Int.mul_nonneg h h
    have ha : 0 ≤ -a := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg ha ha
  have h : 0 ≤ 2 * sum l (fun i => x i * lap l W x i) := by
    rw [energy_identity l W x x sym]
    exact energy_pos_sum _ _ (fun i => energy_pos_sum _ _ (fun j =>
      Int.mul_nonneg (pos i j) (sq _)))
  omega

end Minc.Graph
