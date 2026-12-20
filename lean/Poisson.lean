import Graph

/-!
Integral form of the Poisson equation on a complete graph. Eliminate one
vertex at a time. At each step the nonzero degree clears all denominators,
including the denominator in the reconstruction of the deleted coordinate.
-/
namespace Minc.Graph
variable {n : Nat}

private theorem cons_sum (a : Fin n) (l : List (Fin n)) (f : Fin n → Int) :
    sum (a :: l) f = f a + sum l f := by simp [sum]

private theorem on_list (l : List (Fin n)) (f g : Fin n → Int)
    (h : ∀ j ∈ l, f j = g j) : sum l f = sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [cons_sum,cons_sum,h a (by simp),ih (fun j hj => h j (by simp [hj]))]

private theorem degree_pos (l : List (Fin n)) (a : Fin n → Int) (hne : l ≠ [])
    (hp : ∀ j ∈ l, 0 < a j) : 0 < sum l a := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons j l ih =>
    rw [cons_sum]
    have h := hp j (by simp)
    by_cases e : l = []
    · simp [e,sum,h]
    exact Int.add_pos h (ih e (fun i hi => hp i (by simp [hi])))

private theorem reduced_sum (l : List (Fin n)) (a b : Fin n → Int) (D t : Int) :
    sum l (fun i => D * b i + a i * t) = D * sum l b + sum l a * t := by
  induction l with
  | nil => simp [sum]
  | cons j l ih =>
    rw [cons_sum,cons_sum,cons_sum,ih,Int.mul_add,Int.add_mul]
    omega

private theorem recover_head (l : List (Fin n)) (a z : Fin n → Int) (D t : Int) :
    sum l (fun j => a j * (t - D * z j)) =
    sum l a * t - D * sum l (fun j => a j * z j) := by
  induction l with
  | nil => simp [sum]
  | cons j l ih =>
    rw [cons_sum,cons_sum,cons_sum,ih,Int.add_mul,Int.mul_add,Int.mul_sub,
      Int.mul_left_comm (a j) D]
    omega

private theorem recover_tail (l : List (Fin n)) (a w z : Fin n → Int) (D t v : Int) :
    sum l (fun j => (D * w j + v * a j) * (t - z j)) =
    sum l (fun j => w j * (D * t - D * z j)) +
      v * (sum l a * t - sum l (fun j => a j * z j)) := by
  induction l with
  | nil => simp [sum]
  | cons j l ih =>
    rw [cons_sum,cons_sum,cons_sum,cons_sum,ih]
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega

/-- Solve a zero-sum forcing term over the integers up to a positive scale.
No condition is needed on the diagonal of the weight matrix. -/
theorem solve (cs : List (Fin n)) (W : Fin n → Fin n → Int) (b : Fin n → Int)
    (nd : cs.Nodup) (sym : ∀ i ∈ cs, ∀ j ∈ cs, W i j = W j i)
    (pos : ∀ i ∈ cs, ∀ j ∈ cs, i ≠ j → 0 < W i j) (zero : sum cs b = 0) :
    ∃ y : Fin n → Int, ∃ c : Int, 0 < c ∧ ∀ i ∈ cs, lap cs W y i = c * b i := by
  induction cs generalizing W b with
  | nil => exact ⟨fun _ => 0,1,by decide,by simp⟩
  | cons h l ih =>
    by_cases hempty : l = []
    · subst l
      simp [sum] at zero
      exact ⟨fun _ => 0,1,by decide,by simp [lap,sum,zero]⟩
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp nd
    let a := W h
    let D := sum l a
    have diff (i : Fin n) (hi : i ∈ l) : i ≠ h := fun e => hne (e ▸ hi)
    have ha (i : Fin n) (hi : i ∈ l) : 0 < a i :=
      pos h (by simp) i (by simp [hi]) (Ne.symm (diff i hi))
    have hd : 0 < D := degree_pos l a hempty ha
    let V := fun i j => D * W i j + a i * a j
    let f := fun i => D * b i + a i * b h
    have vs (i : Fin n) (hi : i ∈ l) (j : Fin n) (hj : j ∈ l) : V i j = V j i := by
      unfold V
      rw [sym i (by simp [hi]) j (by simp [hj]),Int.mul_comm (a i)]
    have vp (i : Fin n) (hi : i ∈ l) (j : Fin n) (hj : j ∈ l) (ne : i ≠ j) : 0 < V i j :=
      Int.add_pos (Int.mul_pos hd (pos i (by simp [hi]) j (by simp [hj]) ne))
        (Int.mul_pos (ha i hi) (ha j hj))
    have fz : sum l f = 0 := by
      rw [cons_sum] at zero
      unfold f
      rw [reduced_sum]
      change D * sum l b + D * b h = 0
      rw [← Int.mul_add,Int.add_comm,zero,Int.mul_zero]
    obtain ⟨z,c,hc,eq⟩ := ih V f hnd vs vp fz
    let S := sum l (fun j => a j * z j)
    let y := fun i => if i = h then c * b h + S else D * z i
    have yh : y h = c * b h + S := by simp [y]
    have yl (i : Fin n) (hi : i ∈ l) : y i = D * z i := by simp [y,diff i hi]
    have el (i : Fin n) : lap (h :: l) W y i =
        W i h * (y i - y h) + sum l (fun j => W i j * (y i - D * z j)) := by
      rw [lap,cons_sum]
      apply congrArg (fun t : Int => W i h * (y i - y h) + t)
      apply on_list
      intro j hj
      rw [yl j hj]
    refine ⟨y,D*c,Int.mul_pos hd hc,?_⟩
    intro i hi
    rw [el]
    rcases List.mem_cons.mp hi with e | hi
    · subst i
      rw [Int.sub_self,Int.mul_zero,Int.zero_add,recover_head,yh]
      change D * (c * b h + S) - D * S = D * c * b h
      rw [Int.mul_add,Int.add_sub_cancel,Int.mul_assoc]
    · have e := eq i hi
      unfold lap V f at e
      rw [recover_tail] at e
      change sum l (fun j => W i j * (D * z i - D * z j)) +
        a i * (D * z i - S) = c * (D * b i + a i * b h) at e
      rw [yl i hi,yh,sym i (by simp [hi]) h (by simp)]
      change a i * (D * z i - (c * b h + S)) +
        sum l (fun j => W i j * (D * z i - D * z j)) = D*c*b i
      simp only [Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at e ⊢
      omega

end Minc.Graph
