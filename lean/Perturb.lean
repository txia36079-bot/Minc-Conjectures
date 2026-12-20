import Hessian

/-!
The degree-d polynomial formed by d rows of N A + 1 has leading coefficient
given by the same permanent of A. Since all coefficients are nonnegative,
its value at one also bounds the normalized remainder.
-/
namespace Minc.Hessian
variable {n : Nat}

def bump (A : Matrix n) (N : Nat) : Matrix n := fun i j => N * A i j + 1

theorem bump_positive (A : Matrix n) (N : Nat) (i j : Fin n) : 0 < bump A N i j :=
  Nat.succ_pos _

private def Bounds (N P x y z : Nat) : Prop :=
  P*x ≤ y ∧ y ≤ P*z ∧ y*N ≤ P*x*N + P*z

private theorem times_entry {N P x y z : Nat} (a : Nat) (hn : 1 ≤ N)
    (h : Bounds N P x y z) :
    Bounds N (P*N) (a*x) ((N*a+1)*y) ((a+1)*z) := by
  obtain ⟨hl,hu,he⟩ := h
  refine ⟨?_,?_,?_⟩
  · calc
      P*N*(a*x) = N*a*(P*x) := by ac_rfl
      _ ≤ (N*a+1)*y := Nat.mul_le_mul (Nat.le_succ _) hl
  · calc
      (N*a+1)*y ≤ (N*(a+1))*(P*z) := by
        apply Nat.mul_le_mul _ hu
        rw [Nat.mul_succ]
        omega
      _ = P*N*((a+1)*z) := by ac_rfl
  · calc
      (N*a+1)*y*N = N*a*(y*N) + y*N := by
        rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_assoc]
      _ ≤ N*a*(P*x*N+P*z) + P*z*N :=
        Nat.add_le_add (Nat.mul_le_mul_left _ he) (Nat.mul_le_mul_right _ hu)
      _ = P*N*(a*x)*N + P*N*((a+1)*z) := by
        simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]
        ac_rfl

private theorem bound_sum (N P : Nat) (l : List (Fin n)) (f g h : Fin n → Nat)
    (hb : ∀ j, Bounds N P (f j) (g j) (h j)) :
    Bounds N P (l.map f).sum (l.map g).sum (l.map h).sum := by
  induction l with
  | nil => simp [Bounds]
  | cons j l ih =>
    obtain ⟨hl,hu,he⟩ := hb j
    obtain ⟨hl',hu',he'⟩ := ih
    simp only [Bounds,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul]
    omega

private theorem expansion (A : Matrix n) (rs cs : List (Fin n)) (N : Nat) (hn : 1 ≤ N) :
    Bounds N (N^rs.length) (expand A rs cs) (expand (bump A N) rs cs)
      (expand (bump A 1) rs cs) := by
  induction rs generalizing cs with
  | nil => simp [Bounds,expand]
  | cons r rs ih =>
    simp only [List.length_cons,Nat.pow_succ,expand]
    apply bound_sum
    intro j
    simpa only [bump,Nat.one_mul] using times_entry (A r j) hn (ih (cs.erase j))

private theorem each_bound (A : Matrix n) (rs cs : List (Fin n)) (N : Nat)
    (hn : 1 ≤ N) (i j : Fin n) :
    Bounds N (N^rs.length) (weight A rs cs i j) (weight (bump A N) rs cs i j)
      (weight (bump A 1) rs cs i j) := by
  by_cases e : i = j
  · simp [e,Bounds]
  · simp only [weight,if_neg e]
    exact expansion _ _ _ _ hn

private theorem sum_dominates (l : List (Fin n)) (f : Fin n → Nat) (i : Fin n) (hi : i ∈ l) :
    f i ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with e | hm
    · subst j; omega
    · have := ih hm; omega

theorem weight_bound (A : Matrix n) (rs cs : List (Fin n)) :
    ∃ C : Int, 0 ≤ C ∧ ∀ N : Nat, 1 ≤ N → ∀ i j : Fin n,
      0 ≤ (weight (bump A N) rs cs i j : Int) - (N : Int)^rs.length * (weight A rs cs i j : Int) ∧
      ((weight (bump A N) rs cs i j : Int) - (N : Int)^rs.length * (weight A rs cs i j : Int))
        * (N : Int) ≤ C * (N : Int)^rs.length := by
  let w := weight (bump A 1) rs cs
  let row := fun i => ((List.finRange n).map (w i)).sum
  let K := ((List.finRange n).map row).sum
  refine ⟨K,Int.ofNat_nonneg _,?_⟩
  intro N hn i j
  have hK : w i j ≤ K := Nat.le_trans
    (sum_dominates _ (w i) j (Laplace.member j)) (sum_dominates _ row i (Laplace.member i))
  obtain ⟨hl,_,he⟩ := each_bound A rs cs N hn i j
  have upper := Nat.le_trans he (Nat.add_le_add_left (Nat.mul_le_mul_left (N^rs.length) hK) _)
  have e := Int.ofNat_le.mpr upper
  have l := Int.ofNat_le.mpr hl
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at e l
  rw [Int.sub_mul,Int.mul_comm (K : Int)]
  omega

end Minc.Hessian
