import GridTaylor
import GridBound

namespace Minc.Grid

private theorem common {ι : Type} (l : List ι) (p : ι → Nat → Prop)
    (hp : ∀ i, ∃ C, ∀ N, C ≤ N → p i N) :
    ∃ K, ∀ N, K ≤ N → ∀ i ∈ l, p i N := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons i l ih =>
    obtain ⟨K,h⟩ := ih
    obtain ⟨C,g⟩ := hp i
    refine ⟨K+C,?_⟩
    intro N hn j hj
    rcases List.mem_cons.mp hj with e|m
    · subst j; exact g N (by omega)
    exact h N (by omega) j m

theorem Taylor.remainder {m : Nat} {F D : Field} (h : Taylor m F D) :
    ∃ C : Nat, ∀ N : Nat, C ≤ N → ∀ t : Nat, t < N →
      bounded ((N:Int)^m) ((N:Int)*(delta F N t-D N t)) := by
  obtain ⟨C,g⟩ := h
  refine ⟨C,?_⟩
  intro N hn t ht
  have r := Nat.le_trans (g N t ht).2.2 (Nat.mul_le_mul_right (N^m) hn)
  rw [Nat.mul_assoc] at r
  have b := Int.ofNat_le.mpr (Nat.le_of_mul_le_mul_left r (show 0<N by omega))
  rw [bounded_scaled_iff _ _ _ (Int.ofNat_nonneg _)]
  simpa only [Int.natCast_mul,Int.natCast_pow] using b

/-- A uniform first variation estimate inside a box keeps all coordinates
in that box. The degree may depend on the coordinate. -/
theorem control {ι : Type} (l : List ι) (all : ∀ i, i ∈ l)
    (F D : ι → Field) (m : ι → Nat) (B E : ι → Int)
    (tay : ∀ i, Taylor (m i) (F i) (D i))
    (slack : ∀ i, E i < B i)
    (start : ∀ N : Nat, 0 < N → ∀ i, bounded (B i*(N:Int)^m i) (F i N 0))
    (step : ∀ N t : Nat, t < N →
      (∀ i, bounded (2*B i*(N:Int)^m i) (F i N t)) →
      ∀ i, bounded (E i*(N:Int)^m i) ((N:Int)*D i N t)) :
    ∃ K : Nat, ∀ N : Nat, K ≤ N → ∀ t : Nat, t ≤ N → ∀ i,
      bounded ((t:Int)*((N:Int)*(E i+1))*(N:Int)^m i)
        ((N:Int)^2*(F i N t-F i N 0)) ∧
      bounded (2*B i*(N:Int)^m i) (F i N t) := by
  obtain ⟨C,rem⟩ := common l (fun i N => ∀ t : Nat, t < N →
    bounded ((N:Int)^m i) ((N:Int)*(delta (F i) N t-D i N t))) (fun i => (tay i).remainder)
  refine ⟨C+1,?_⟩
  intro N hn
  have p : 0 < (N:Int) := by omega
  have h := grid_bound_family F N m B (fun i => E i+1) (fun _ => 0) (start N (by omega))
  simp only [Int.add_zero] at h
  apply h
  · intro i
    exact Int.mul_le_mul_of_nonneg_left (slack i) (Int.le_of_lt p)
  intro t ht box i
  have a := step N t ht box i
  have b := rem N (by omega) i (all i) t ht
  unfold bounded at a b ⊢
  unfold delta at b
  rw [Int.mul_sub] at b
  rw [Int.mul_assoc,Int.add_mul,Int.one_mul,Int.pow_succ,Int.pow_succ,Int.pow_zero,
    Int.one_mul,Int.mul_assoc,← Int.mul_neg]
  exact ⟨Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt p),
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt p)⟩
end Minc.Grid
