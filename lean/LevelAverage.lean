import Coordinate

namespace Minc
variable {n : Nat}

/-- Averaging a tilt estimate over row z gives a comparison of overlaps.
Only the support of z needs a pointwise estimate. -/
theorem level_average (A : Matrix n) (z v w : Fin n) (B : Int)
    (h : ∀ j, 0 < A z j →
      -(B * (minor A [v] [j] : Int)) ≤ (per A : Int) * tiltNum A v w j ∧
      (per A : Int) * tiltNum A v w j ≤ B * (minor A [v] [j] : Int)) :
    let P := (per A : Int)
    let d := (overlapNum A v w : Int)
    let X := (overlapNum A v z : Int)
    let Y := (overlapNum A w z : Int);
    -(B*X) ≤ P*(P*X-d*Y) ∧ P*(P*X-d*Y) ≤ B*X := by
  intro P d X Y
  let f := fun j => A z j * minor A [v] [j]
  let g := fun j => A z j * minor A [w] [j]
  have point (j) :
      -(B * (f j : Int)) ≤ P*(P*f j-d*g j) ∧ P*(P*f j-d*g j) ≤ B * (f j : Int) := by
    by_cases p : 0 < A z j
    · have l := Int.mul_le_mul_of_nonneg_left (h j p).1 (Int.ofNat_nonneg (A z j))
      have r := Int.mul_le_mul_of_nonneg_left (h j p).2 (Int.ofNat_nonneg (A z j))
      simpa only [P,d,f,g,tiltNum,Int.natCast_mul,Int.mul_neg,Int.mul_sub,
        Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using And.intro l r
    simp [f,g,Nat.eq_zero_of_not_pos p]
  have all (xs : List (Fin n)) :
      let x := ((xs.map f).sum : Int)
      let y := ((xs.map g).sum : Int);
      -(B*x) ≤ P*(P*x-d*y) ∧ P*(P*x-d*y) ≤ B*x := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      have a := point j
      simp only [List.map_cons,List.sum_cons,Int.natCast_add,Int.mul_add,Int.mul_sub] at ih a ⊢
      omega
  exact all (List.finRange n)

end Minc
