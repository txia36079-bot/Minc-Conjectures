import NearBall
import SparseCandidate
import Cancellation
import Positive

namespace Minc
variable {n k q d : Nat} {A : Matrix n}

/-- Entrywise comparison of minor rows also controls all their overlaps. -/
theorem ball_overlap (u s v : Fin n) (c : Nat)
    (h : ∀ i, d*minor A [u] [i] ≤ d*minor A [s] [i] + c*minor A [u] [i]) :
    d*overlapNum A u v ≤ d*overlapNum A s v + c*overlapNum A u v := by
  unfold overlapNum
  rw [Laplace.mul, Laplace.mul, Laplace.mul, ← Laplace.add]
  generalize List.finRange n = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    apply Nat.add_le_add _ ih
    have a := Nat.mul_le_mul_left (A v i) (h i)
    simpa only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using a

theorem ball_through_center (ℓ d x y z : Nat)
    (a : d*x ≤ d*y + 2*ℓ*x) (b : d*y ≤ d*z + 2*ℓ*y) :
    d*x ≤ d*z + 4*ℓ*x := by
  rw [show 4*ℓ*x = 2*ℓ*x + 2*ℓ*x by rw [← Nat.add_mul, show 2*ℓ+2*ℓ = 4*ℓ by omega]]
  by_cases le : y ≤ x
  · have := Nat.mul_le_mul_left (2*ℓ) le
    omega
  have t := Nat.mul_le_mul_left (d-2*ℓ) (Nat.le_of_not_ge le)
  rw [Nat.sub_mul, Nat.sub_mul] at t
  omega

theorem ball_close_scalar (ℓ d P x h : Int) (hd : 0 < d) (hl : 0 < ℓ)
    (hp : 0 ≤ P) (hx : 0 ≤ x) (large : 8*ℓ ≤ d) (wide : 8*ℓ*P ≤ d*h)
    (a : d*x ≤ d*P + 4*ℓ*x) (b : d*P ≤ d*x + 4*ℓ*P) :
    -h ≤ x-P ∧ x-P ≤ h := by
  rw [Int.mul_assoc 8] at wide
  rw [Int.mul_assoc 4] at a b
  have nn := Int.mul_nonneg (Int.le_of_lt hl) hp
  have cmp := Int.mul_le_mul_of_nonneg_right large hx
  rw [Int.mul_assoc 8] at cmp
  have le : x ≤ 2*P := by
    apply Int.le_of_mul_le_mul_left _ hd
    rw [Int.mul_left_comm d 2]
    omega
  have ex := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt hl)
  rw [Int.mul_left_comm ℓ 2] at ex
  constructor
  · apply Int.le_of_mul_le_mul_left _ hd
    rw [Int.mul_neg, Int.mul_sub]
    omega
  · apply Int.le_of_mul_le_mul_left _ hd
    rw [Int.mul_sub]
    omega

theorem ball_group (hm : LocalMinimum A k q) (hq : q*2 ≤ k) (hk : 2 ≤ k)
    (hd : 2*d*d ≤ k) (u : Fin n) (ℓ : Nat) (pos : 0 < ℓ) (len : ℓ ≤ n)
    (h : Int) (large : 8*ℓ ≤ d) (wide : 100*(ℓ:Int)*per A ≤ (d:Int)*h) :
    ∃ rows : List (Fin n), rows.Nodup ∧ rows.length = ℓ ∧ u ∈ rows ∧
      ∀ v ∈ rows, ∀ w ∈ rows, InBand A h v w := by
  obtain ⟨rows,nd,sz,good⟩ := hm.near_ball hq hk hd u ℓ len
  let p := fun v => ∀ i,
    d*minor A [v] [i] ≤ d*minor A [u] [i] + 2*ℓ*minor A [v] [i] ∧
    d*minor A [u] [i] ≤ d*minor A [v] [i] + 2*ℓ*minor A [u] [i]
  obtain ⟨xs,nx,lx,mem,g⟩ := include_candidate rows nd sz pos p u good (by intro i; omega)
  refine ⟨xs,nx,lx,mem,?_⟩
  intro v hv w hw
  have forward := ball_through_center ℓ d _ _ _
    (ball_overlap (A := A) v u w _ (fun i => (g v hv i).1))
    (ball_overlap (A := A) u w w _ (fun i => (g w hw i).2))
  have backward := ball_through_center ℓ d _ _ _
    (ball_overlap (A := A) w u w _ (fun i => (g w hw i).1))
    (ball_overlap (A := A) u v w _ (fun i => (g v hv i).2))
  rw [show overlapNum A w w = per A from (laplace_row A w).symm] at forward backward
  have a := Int.ofNat_le.mpr forward
  have b := Int.ofNat_le.mpr backward
  simp only [Int.natCast_add, Int.natCast_mul, show ((4:Nat):Int) = 4 from rfl] at a b
  exact ball_close_scalar ℓ d (per A) (overlapNum A v w) h (by omega) (by omega)
    (Int.ofNat_nonneg _) (Int.ofNat_nonneg _) (by omega) (by
      have nn := Int.mul_nonneg (Int.ofNat_nonneg ℓ) (Int.ofNat_nonneg (per A))
      rw [Int.mul_assoc 100] at wide
      rw [Int.mul_assoc 8]
      omega) a b

theorem ball_group_small (hm : LocalMinimum A k q) (hq : q*2 ≤ k) (hk : 2 ≤ k)
    (hd : 2*d*d ≤ k) (u : Fin n) (ℓ : Nat) (pos : 0 < ℓ) (len : ℓ ≤ n)
    (h : Int) (small : h ≤ per A) (wide : 100*(ℓ:Int)*per A ≤ (d:Int)*h) :
    ∃ rows : List (Fin n), rows.Nodup ∧ rows.length = ℓ ∧ u ∈ rows ∧
      ∀ v ∈ rows, ∀ w ∈ rows, InBand A h v w := by
  have hp := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have large := Int.le_of_mul_le_mul_right
    (Int.le_trans wide (Int.mul_le_mul_of_nonneg_left small (Int.ofNat_nonneg _))) hp
  exact ball_group hm hq hk hd u ℓ pos len h (by omega) wide

end Minc
