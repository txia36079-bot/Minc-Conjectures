import Hessian
namespace Minc.Hessian
variable {n : Nat}

theorem clear_scale (cs : List (Fin n)) (a x : Fin n → Int)
    (nd : cs.Nodup) (ha : ∀ i ∈ cs, 0 < a i) :
    ∃ c : Int, 0 < c ∧ ∃ z : Fin n → Int, ∀ i ∈ cs, a i * z i = c * x i := by
  induction cs with
  | nil => exact ⟨1, by decide, x, by simp⟩
  | cons i cs ih =>
    obtain ⟨out, ht⟩ := List.nodup_cons.mp nd
    obtain ⟨c,hc,z,hz⟩ := ih ht (fun j h => ha j (by simp [h]))
    refine ⟨a i*c, Int.mul_pos (ha i (by simp)) hc,
      fun j => if j = i then c*x i else a i*z j, ?_⟩
    intro j h
    rcases List.mem_cons.mp h with e|e
    · subst j; simp [Int.mul_assoc]
    · have ne : j ≠ i := fun eq => out (eq ▸ e)
      dsimp only
      rw [if_neg ne, Int.mul_left_comm, hz j e, Int.mul_assoc]

private theorem factor_sum (l : List (Fin n)) (f g : Fin n → Int) (c : Int)
    (h : ∀ i ∈ l, f i = c*g i) : (l.map f).sum = c*(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      ih (fun i hi => h i (by simp [hi])), h a (by simp), Int.mul_add]

variable (A : Matrix n) (rs cs : List (Fin n))
theorem factor_form (x y z w : Fin n → Int) (c d : Int)
    (hx : ∀ i ∈ cs, x i = c*z i) (hy : ∀ j ∈ cs, y j = d*w j) :
    form A rs cs x y = (c*d)*form A rs cs z w := by
  unfold form
  apply factor_sum
  intro i hi
  apply factor_sum
  intro j hj
  simp only [hx i hi, hy j hj, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
