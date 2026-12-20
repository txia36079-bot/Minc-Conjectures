import Ratio
import Extremes
namespace Minc
variable {n k q d : Nat} {A : Matrix n} {u s : Fin n}

private theorem root_step (x y : Int) (hy : 0 ≤ y) (hxy : y ≤ x) (hd : 2*d*d ≤ k)
    (bound : (k:Int)*(x-y)*(x-y) ≤ 2*x*x) : (d:Int)*x ≤ (d:Int)*y+x := by
  have h := Int.ofNat_le.mpr hd
  simp only [Int.natCast_mul, show ((2:Nat):Int) = 2 from rfl] at h
  have z := Int.sub_nonneg_of_le hxy
  have aux := Int.le_trans (Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right h z) z) bound
  apply Int.le_of_not_gt
  intro bad
  have big : x < (d:Int)*(x-y) := by rw [Int.mul_sub]; omega
  have hx : 0 ≤ x := by omega
  have h₁ := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt big) hx
  have h₂ := Int.mul_lt_mul_of_pos_left big (Int.lt_of_le_of_lt hx big)
  have h₃ := Int.mul_lt_mul_of_pos_left (Int.lt_of_le_of_lt h₁ h₂) (show (0:Int)<2 by decide)
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at aux h₃
  omega

theorem LocalMinimum.step_ratio (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 2 ≤ k) (hd : 2*d*d ≤ k) (e : Arc A k u s) (i : Fin n) :
    d * minor A [u] [i] ≤ d * minor A [s] [i] + minor A [u] [i] := by
  by_cases eq : u = s
  · subst s; omega
  by_cases h : minor A [s] [i] ≤ minor A [u] [i]
  · have a := root_step _ _ (Int.ofNat_nonneg _) (Int.ofNat_le.mpr h) hd
      (ratio_arc A u s i hm hq hk eq e h)
    exact Int.ofNat_le.mp (by simpa only [Int.natCast_add,Int.natCast_mul] using a)
  · have := Nat.mul_le_mul_left d (Nat.le_of_not_ge h)
    omega

def Near (A : Matrix n) (d : Nat) (u s : Fin n) :=
  ∀ i, d * minor A [u] [i] ≤ d * minor A [s] [i] + 2 * minor A [u] [i]

theorem LocalMinimum.two_ratio (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 2 ≤ k) (hd : 2*d*d ≤ k) (e : Digraph.Two (Arc A k) u s) : Near A d u s := by
  intro i
  rcases e with arc | ⟨t,h,g⟩
  · have := hm.step_ratio hq hk hd arc i
    omega
  have a := hm.step_ratio hq hk hd h i
  have b := hm.step_ratio hq hk hd g i
  by_cases small : minor A [t] [i] ≤ minor A [u] [i]
  · omega
  have le := Nat.mul_le_mul_left d (Nat.le_of_not_ge small)
  have sub := Nat.mul_le_mul_left (d-1) (Nat.le_of_not_ge small)
  rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at sub
  omega

theorem LocalMinimum.close_cross (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 2 ≤ k) (hd : 2*d*d ≤ k) (p : Fin n → Bool)
    (hp : ∃ i, p i = true) (hn : ∃ i, p i = false) :
    ∃ u s, p u = true ∧ p s = false ∧ Near A d u s ∧ Near A d s u := by
  obtain ⟨u,s,h,g,a,b⟩ := hm.short_cross hq hk p hp hn
  exact ⟨u,s,h,g,hm.two_ratio hq hk hd a,hm.two_ratio hq hk hd b⟩

theorem Near.overlap (h : Near A d u s) (v : Fin n) :
    d * overlapNum A u v ≤ d * overlapNum A s v + 2 * overlapNum A u v := by
  unfold overlapNum
  rw [Laplace.mul,Laplace.mul,Laplace.mul,← Laplace.add]
  generalize List.finRange n = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    apply Nat.add_le_add _ ih
    have a := Nat.mul_le_mul_left (A v i) (h i)
    simpa only [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using a
end Minc

namespace Minc
variable {n k q d : Nat} {A : Matrix n}

/-- A multiplicative intermediate value bound without logarithms. -/
theorem LocalMinimum.cross_level (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 2 ≤ k) (hd : 2*d*d ≤ k) (v low high : Fin n) (b t : Nat)
    (hl : b * overlapNum A low v < t) (hh : t ≤ b * overlapNum A high v) :
    ∃ u s, b * overlapNum A u v < t ∧ t ≤ b * overlapNum A s v ∧
      Near A d u s ∧ Near A d s u ∧ (d-2)*t ≤ d*(b*overlapNum A u v) := by
  let p := fun i => decide (b * overlapNum A i v < t)
  obtain ⟨u,s,hu,hs,us,su⟩ := hm.close_cross hq hk hd p
    ⟨low,by simp [p,hl]⟩ ⟨high,by simp [p,Nat.not_lt_of_ge hh]⟩
  have hlo : b * overlapNum A u v < t := of_decide_eq_true hu
  have hhi : t ≤ b * overlapNum A s v := Nat.le_of_not_lt (of_decide_eq_false hs)
  refine ⟨u,s,hlo,hhi,us,su,?_⟩
  have e := Nat.mul_le_mul_left b (su.overlap v)
  rw [Nat.mul_add, Nat.mul_left_comm b d, Nat.mul_left_comm b d,
    Nat.mul_left_comm b 2] at e
  apply Nat.le_trans (Nat.mul_le_mul_left (d-2) hhi)
  rw [Nat.sub_mul]
  omega
end Minc
