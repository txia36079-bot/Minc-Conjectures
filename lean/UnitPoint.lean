import PointBound
import SecondRough

namespace Minc
open Kernel Average
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

private theorem sum_contains (xs : List (Fin n)) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i)
    (i : Fin n) (hi : i ∈ xs) : f i ≤ (xs.map f).sum := by
  have nn (l : List (Fin n)) : 0 ≤ (l.map f).sum := by
    induction l with
    | nil => exact Int.le_refl _
    | cons a l h => exact Int.add_nonneg (hf a) h
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with e|h
    · subst a; exact Int.le_add_of_nonneg_right (nn xs)
    · exact Int.le_trans (ih h) (Int.le_add_of_nonneg_left (hf a))

/-- The selected product is one nonnegative summand in the Laplace
expansion of the first minor. -/
theorem second_summand (A : Matrix n) (u s i j : Fin n) (hus : u ≠ s) :
    second A u s i j * (A s i : Int) ≤ (minor A [u] [j] : Int) := by
  rw [← background_is A u s j hus, h_unit, Int.mul_comm]
  apply sum_contains _ (fun l => row A s l * second A u s l j) _ i (Laplace.member i)
  intro t
  apply Int.mul_nonneg (Int.ofNat_nonneg _)
  unfold second
  split
  · exact Int.le_refl _
  · exact Int.ofNat_nonneg _

theorem unit_point (hus : u ≠ s) (i : Fin n)
    (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (nn : 0 ≤ m) (width : 5000000000*m ≤ (per A : Int))
    (cap : (k:Int)*minor A [u] [i] ≤ 2*(overlapNum A u s:Int))
    (gap : A u i + A s i < k) (j : Fin n) (hji : j ≠ i) :
    let P := (per A : Int)
    let d := (overlapNum A u s : Int)
    let c := (minor A [u] [i] : Int)
    let cj := (minor A [u] [j] : Int)
    let h := second A u s i j
    ( -(42*m*c*cj) ≤ P*(c*cj-d*h+c*h*(A s i : Int)) ∧
      P*(c*cj-d*h+c*h*(A s i : Int)) ≤ 42*m*c*cj) := by
  intro P d c cj h
  obtain ⟨D,hd,b,hb,hw,mass,est⟩ :=
    unit_estimate hus i bands hm hk budget (by omega) gap
  have lo : 0 ≤ h*(A s i:Int) :=
    Int.mul_nonneg (second_rough hus hm hk budget i j).1 (Int.ofNat_nonneg _)
  have hi : h*(A s i:Int) ≤ cj := second_summand A u s i j hus
  have hc : 0 ≤ cj := Int.ofNat_nonneg _
  have yy : -cj ≤ -(h*(A s i:Int)) ∧ -(h*(A s i:Int)) ≤ cj := by omega
  let L := Schur.M (background A u s) (row A s) (meanNumerator A u s i b) (unitZ j)
  have pt := point_bound i bands hm hk budget nn width cap D hd b hb
    (c*cj-d*h) (-(h*(A s i:Int))) (cj*cj) cj cj L (Int.mul_nonneg hc hc)
    hc (Int.le_refl _) hc yy hw mass (est j hji).1 (est j hji).2
  have eq : 21*m*c*(cj+cj) = 42*m*c*cj := by
    rw [show (42 : Int) = 21+21 from rfl, Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add]
  rw [eq, Int.mul_neg, Int.sub_neg, ← Int.mul_assoc c h] at pt
  exact pt

end Minc
