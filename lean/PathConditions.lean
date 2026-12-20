import PathDrift
import PathInitial
import PathVariation
import PathWitness
import PathFloor

namespace Minc.Path
open Grid
variable {n k q ℓ W : Nat} {A : Matrix n} {U V : List (Fin n)}
  {e r T L : Int}

structure Conditions (A : Matrix n) (U V : List (Fin n)) (k q ℓ W : Nat)
    (e r L : Int) : Prop where
  localMin : LocalMinimum A k q
  large : 8 ≤ k
  budget : q*3 ≤ k
  groups : GroupRows A U V ℓ e r
  size : 3 ≤ ℓ
  width : (W:Int)*r ≤ (per A:Int)
  narrow : 1000 ≤ W
  floor : (per A:Int)*per A ≤ (k:Int)*(e*e)
  positive : 0 < e
  factor : 1000 ≤ L
  separation : L*e ≤ r
  small : L*ℓ*e*e ≤ (per A:Int)*per A

theorem Conditions.er (h : Conditions A U V k q ℓ W e r L) : e ≤ r := by
  have p := Int.mul_le_mul_of_nonneg_right (show 1 ≤ L by have := h.factor; omega)
    (Int.le_of_lt h.positive)
  rw [Int.one_mul] at p
  exact Int.le_trans p h.separation

theorem Conditions.pr (h : Conditions A U V k q ℓ W e r L) : 0 < r :=
  Int.lt_of_lt_of_le h.positive h.er

theorem Conditions.cap (h : Conditions A U V k q ℓ W e r L) :
    1000*r ≤ (per A:Int) :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h.narrow)
    (Int.le_of_lt h.pr)) h.width

theorem Conditions.hp (h : Conditions A U V k q ℓ W e r L) : 0 < per A :=
  per_pos A h.localMin.1 (by have := h.large; omega)

theorem Conditions.initial (h : Conditions A U V k q ℓ W e r L)
    (i : Index n) (hi : valid (U++V) i) :
    bounded (10^33 * scale A U V e r i) (value A A i) :=
  Path.initial h.groups h.localMin (by have := h.large; omega) h.budget
    (Int.le_refl _) h.er h.positive h.cap h.floor i hi

end Minc.Path
