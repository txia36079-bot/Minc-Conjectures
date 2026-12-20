import BallGroups

namespace Minc
variable {n k q d : Nat} {A : Matrix n}

/-- Inside a ball, replacing either reference row in an overlap with any
external row changes that overlap by at most h, provided the original
overlap is at most twice the permanent. -/
theorem ball_control (hm : LocalMinimum A k q) (hq : q*2 ≤ k) (hk : 2 ≤ k)
    (hd : 2*d*d ≤ k) (u : Fin n) (ℓ : Nat) (pos : 0 < ℓ) (len : ℓ ≤ n)
    (h : Int) (large : 8*ℓ ≤ d) (wide : 100*(ℓ:Int)*per A ≤ (d:Int)*h) :
    ∃ rows : List (Fin n), rows.Nodup ∧ rows.length = ℓ ∧ u ∈ rows ∧
      (∀ v ∈ rows, ∀ w ∈ rows, InBand A h v w) ∧
      ∀ v ∈ rows, ∀ w, (overlapNum A u w:Int) ≤ 2*per A →
        -h ≤ (overlapNum A v w:Int)-overlapNum A u w ∧
          (overlapNum A v w:Int)-overlapNum A u w ≤ h := by
  obtain ⟨rows,nd,sz,good⟩ := hm.near_ball hq hk hd u ℓ len
  let p := fun v => ∀ i,
    d*minor A [v] [i] ≤ d*minor A [u] [i] + 2*ℓ*minor A [v] [i] ∧
    d*minor A [u] [i] ≤ d*minor A [v] [i] + 2*ℓ*minor A [u] [i]
  obtain ⟨xs,nx,lx,mem,g⟩ := include_candidate rows nd sz pos p u good (by intro i; omega)
  have arc (v z w : Fin n) (hv : v ∈ xs) (hz : z ∈ xs) :
      (d:Int)*overlapNum A v w ≤ (d:Int)*overlapNum A z w + 4*(ℓ:Int)*overlapNum A v w := by
    have a := ball_through_center ℓ d _ _ _
      (ball_overlap (A := A) v u w _ (fun i => (g v hv i).1))
      (ball_overlap (A := A) u z w _ (fun i => (g z hz i).2))
    simpa only [Int.natCast_add, Int.natCast_mul, show ((4:Nat):Int) = 4 from rfl]
      using Int.ofNat_le.mpr a
  have cmp (v z w : Fin n) (hv : v ∈ xs) (hz : z ∈ xs)
      (bound : (overlapNum A z w:Int) ≤ 2*per A) :
      -h ≤ (overlapNum A v w:Int)-overlapNum A z w ∧
        (overlapNum A v w:Int)-overlapNum A z w ≤ h := by
    have bw := Int.mul_le_mul_of_nonneg_left bound (Int.ofNat_nonneg ℓ)
    have nn := Int.mul_nonneg (Int.ofNat_nonneg ℓ) (Int.ofNat_nonneg (per A))
    rw [Int.mul_left_comm _ 2] at bw
    rw [Int.mul_assoc 100] at wide
    apply ball_close_scalar ℓ d _ _ h (by omega) (by omega) (Int.ofNat_nonneg _)
      (Int.ofNat_nonneg _) (by omega) _ (arc v z w hv hz) (arc z v w hz hv)
    rw [Int.mul_assoc 8]
    omega
  refine ⟨xs,nx,lx,mem,?_,fun v hv w => cmp v u w hv mem⟩
  intro v hv w hw
  have eq : overlapNum A w w = per A := (laplace_row A w).symm
  have a := cmp v w w hv hw (by omega)
  rw [eq] at a
  exact a

end Minc
