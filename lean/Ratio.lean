import Coordinate

/-!
Coordinate ratios, with P and the denominator minor cleared. In the
notation of the paper, overlapNum A s u is P T_us.
-/
namespace Minc
variable {n k q : Nat} (A : Matrix n) (u s i : Fin n)

private theorem ratio_algebra (d e p x y : Int) (hd : 0 < d)
    (h : (p*x - d*y)*(p*x - d*y) ≤ (p*p-d*e)*(x*x)) :
    e*x*x + d*y*y ≤ 2*p*x*y := by
  apply Int.le_of_mul_le_mul_left _ hd
  rw [show (2 : Int) = 1 + 1 from rfl]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.one_mul,
    Int.mul_one, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h ⊢
  omega

theorem ratio_quadratic (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 2 ≤ k) (hus : u ≠ s) :
    let x := (minor A [u] [i] : Int)
    let y := (minor A [s] [i] : Int)
    (overlapNum A s u : Int)*x*x + (overlapNum A u s : Int)*y*y ≤
      2*(per A : Int)*x*y := by
  have hd : 0 < overlapNum A u s := Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower hq hk u s)
  exact ratio_algebra _ _ _ _ _ (Int.ofNat_pos.mpr hd) (tilt_bound A u s i hus hd)

private theorem arc_algebra (d e p x y k : Int) (hp : 0 < p)
    (hk : 0 ≤ k) (hy : 0 ≤ y) (hxy : y ≤ x)
    (quad : e*x*x + d*y*y ≤ 2*p*x*y)
    (arc : k*p ≤ k*e + 2*p)
    (both : k*p + k*p ≤ k*(d+e) + 2*p) :
    k*(x-y)*(x-y) ≤ 2*x*x := by
  have hx : 0 ≤ x := Int.le_trans hy hxy
  have hsq : y*y ≤ x*x := Int.le_trans (Int.mul_le_mul_of_nonneg_left hxy hy)
    (Int.mul_le_mul_of_nonneg_right hxy hx)
  have h₁ := Int.mul_le_mul_of_nonneg_right arc (Int.sub_nonneg_of_le hsq)
  have h₂ := Int.mul_le_mul_of_nonneg_right both (Int.mul_nonneg hy hy)
  have h₃ := Int.mul_le_mul_of_nonneg_left quad hk
  apply Int.le_of_mul_le_mul_left _ hp
  simp only [show (2 : Int) = 1 + 1 from rfl, Int.mul_add, Int.add_mul, Int.mul_sub,
    Int.sub_mul, Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_left_comm,
    Int.mul_comm] at h₁ h₂ h₃ ⊢
  omega

theorem ratio_arc (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 2 ≤ k) (hus : u ≠ s)
    (arc : k*per A ≤ k*overlapNum A s u + 2*per A)
    (hxy : minor A [s] [i] ≤ minor A [u] [i]) :
    let x := (minor A [u] [i] : Int)
    let y := (minor A [s] [i] : Int)
    (k : Int)*(x-y)*(x-y) ≤ 2*x*x := by
  have h₁ := Int.ofNat_le.mpr arc
  have h₂ := Int.ofNat_le.mpr (overlap_lower_sum A u s hm hq hus)
  simp only [Int.natCast_add, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl] at h₁ h₂
  have hp := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  exact arc_algebra _ _ _ _ _ _ hp (Int.ofNat_nonneg k) (Int.ofNat_nonneg _)
    (Int.ofNat_le.mpr hxy) (ratio_quadratic A u s i hm hq hk hus) h₁ h₂

end Minc
