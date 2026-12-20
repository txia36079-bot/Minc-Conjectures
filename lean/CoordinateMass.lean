import WeightedRow
import BandBackground

namespace Minc
open Average Kernel
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

private theorem mass_sum_le (xs : List (Fin n)) (f g : Fin n → Int) (a b : Int)
    (h : ∀ t ∈ xs, a * f t ≤ b * g t) : a * total xs f ≤ b * total xs g := by
  induction xs with
  | nil => simp [total]
  | cons t xs ih =>
    change a * (f t + total xs f) ≤ b * (g t + total xs g)
    rw [Int.mul_add, Int.mul_add]
    exact Int.add_le_add (h t (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem t hj)))

private theorem mass_scalar (P m U G H g D a b : Int)
    (ha : 0 ≤ a) (hb : b*g = D)
    (coord : -(20*m*(U*G)) ≤ P*(U*G-H*g) ∧ P*(U*G-H*g) ≤ 20*m*(U*G)) :
    (P-20*m)*G*(a*b*b*U) ≤ P*H*D*(a*b) ∧
    P*H*D*(a*b) ≤ (P+20*m)*G*(a*b*b*U) := by
  have low : (P-20*m)*(U*G) ≤ P*(H*g) := by
    rw [Int.sub_mul]
    rw [Int.mul_sub] at coord
    omega
  have high : P*(H*g) ≤ (P+20*m)*(U*G) := by
    rw [Int.add_mul]
    rw [Int.mul_sub] at coord
    omega
  have p : 0 ≤ a*b*b := by
    rw [Int.mul_assoc]
    apply Int.mul_nonneg ha
    by_cases e : 0 ≤ b
    · exact Int.mul_nonneg e e
    exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
  subst D
  simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using
    And.intro (Int.mul_le_mul_of_nonneg_right low p) (Int.mul_le_mul_of_nonneg_right high p)

/-- A two-sided estimate on the mass of the unnormalized coordinate
average. Summing the pointwise bounds does not require dividing by W. -/
theorem coordinate_mass (i : Fin n) (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (_width : 1000*m ≤ (per A : Int)) (D : Int) (b : Fin n → Int)
    (hb : ∀ t ∈ rest u s, 0 < b t ∧ (0 < A t i → b t*gNum A u s t i = D)) :
    let P := (per A : Int)
    let W := total (rest u s) (fun t => (A t i : Int)*b t)
    let Q := H A u s (row A s) (meanNumerator A u s i b) * H A u s (unitZ i) (row A s)
    let M := H A u s (row A s) (row A s) * D * W
    (P-20*m)*Q ≤ P*M ∧ P*M ≤ (P+20*m)*Q := by
  intro P W Q M
  let B := background A u s
  let U := fun t => B.K (row A t) (row A s)
  let G := H A u s (unitZ i) (row A s)
  let V := H A u s (row A s) (row A s)
  let f := fun t => (A t i : Int)*b t*b t*U t
  let w := fun t => (A t i : Int)*b t
  have eq : Q = total (rest u s) f * G := by
    change B.K (row A s) (fun j => total (rest u s)
      (fun t => (A t i : Int)*b t*b t*row A t j)) * G = _
    rw [B.symm,weighted_rows]
  have point (t) (ht : t ∈ rest u s) :
      (P-20*m)*G*f t ≤ P*V*D*w t ∧ P*V*D*w t ≤ (P+20*m)*G*f t := by
    by_cases pos : 0 < A t i
    case neg => simp [f,w,Nat.eq_zero_of_not_pos pos]
    have h := bands t ht pos
    apply mass_scalar P m (U t) G V (gNum A u s t i) D (A t i) (b t)
      (Int.ofNat_nonneg _) ((hb t ht).2 pos)
    have ueq : U t = (overlapNum A u t : Int) := (B.symm _ _).trans h.overlap_H
    have geq : G = (minor A [u] [i] : Int) := by
      unfold G H
      rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm]
      exact unit_first A u s i h.us
    have veq : V = (overlapNum A u s : Int) := h.background_diag
    rw [ueq,geq,veq,gNum,← g_contract A u s t i h.ut.symm h.st.symm]
    exact h.coordinate hm hk budget i
  have low := mass_sum_le (rest u s) f w ((P-20*m)*G) (P*V*D) (fun t ht => (point t ht).1)
  have high := mass_sum_le (rest u s) w f (P*V*D) ((P+20*m)*G) (fun t ht => (point t ht).2)
  rw [eq,show M = V*D*total (rest u s) w from rfl]
  simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using And.intro low high

end Minc
