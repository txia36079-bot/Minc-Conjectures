import Curvature
namespace Minc
open Laplace
variable {n k q : Nat} (A : Matrix n) (u s : Fin n)

private theorem le_total (l : List (Fin n)) (f g : Fin n → Nat)
    (h : ∀ i, f i ≤ g i) : sum l f ≤ sum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih => exact Nat.add_le_add (h i) ih

theorem overlap_lower_sum (hm : LocalMinimum A k q) (hq : q*2 ≤ k) (hus : u ≠ s) :
    k * per A + k * per A ≤
      k * (overlapNum A u s + overlapNum A s u) + 2 * per A := by
  let C := List.finRange n
  have h := le_total C
    (fun i => k * (A u i * minor A [u] [i]) + per A * A u i)
    (fun i => (overlapNum A u s * A u i + k * (A u i * minor A [s] [i])) +
      2 * (A u i * minor A [u] [i])) (by
      intro i
      by_cases e : A u i = 0
      · simp [e]
      have v := Nat.mul_le_mul_left (A u i)
        (averaged_swap A u s i hm hq hus (Nat.pos_of_ne_zero e))
      simpa only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using v)
  have h1 : sum C (fun i => A u i * minor A [u] [i]) = per A := (laplace_row A u).symm
  have h2 : sum C (A u) = k := hm.1.1 u
  rw [Laplace.add, Laplace.add, Laplace.add, ← Laplace.mul, ← Laplace.mul,
    ← Laplace.mul, ← Laplace.mul, ← Laplace.mul, h1, h2, Nat.mul_comm (per A) k,
    Nat.mul_comm (overlapNum A u s) k] at h
  rw [Nat.mul_add]
  exact h

def gapNum : Int := (per A : Int)*per A - (overlapNum A u s : Int)*overlapNum A s u

theorem gap_nonneg (hus : u ≠ s) : 0 ≤ gapNum A u s := by
  have h := Int.ofNat_le.mpr (curvature A u s hus)
  rw [Int.natCast_mul, Int.natCast_mul] at h
  unfold gapNum
  omega

theorem gap_upper (hm : LocalMinimum A k q) (hq : q*2 ≤ k) (hus : u ≠ s) :
    let d := (overlapNum A u s : Int)
    let p := (per A : Int)
    (k : Int)*gapNum A u s ≤ (k : Int)*((d-p)*(d-p)) + 2*d*p := by
  have h := Int.ofNat_le.mpr (overlap_lower_sum A u s hm hq hus)
  simp only [Int.natCast_add, Int.natCast_mul, show ((2:Nat):Int) = 2 from rfl] at h
  have h' := Int.mul_le_mul_of_nonneg_left h (Int.ofNat_nonneg (overlapNum A u s))
  dsimp only [gapNum]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_left_comm,
    Int.mul_comm] at h' ⊢
  omega
end Minc
