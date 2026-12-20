import GridControl
namespace Minc.Grid

private theorem common_rem {ι : Type} (l : List ι) (F D : ι → Field) (m : ι → Nat)
    (tay : ∀ i, Taylor (m i) (F i) (D i)) :
    ∃ K : Nat, ∀ N : Nat, K ≤ N → ∀ i ∈ l, ∀ t : Nat, t < N →
      bounded ((N:Int)^m i) ((N:Int)*(delta (F i) N t-D i N t)) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons i l ih =>
    obtain ⟨K,h⟩ := ih
    obtain ⟨C,g⟩ := (tay i).remainder
    refine ⟨K+C,?_⟩
    intro N hn j hj
    rcases List.mem_cons.mp hj with e|m
    · subst j; exact g N (by omega)
    exact h N (by omega) j m

theorem control_drift {ι : Type} (l : List ι) (all : ∀ i, i ∈ l)
    (F D : ι → Field) (m : ι → Nat) (B E : ι → Int)
    (tay : ∀ i, Taylor (m i) (F i) (D i))
    (nn : ∀ i, 0 ≤ E i) (slack : ∀ i, E i < B i)
    (step : ∀ N t : Nat, t < N →
      (∀ i, bounded (B i*(N:Int)^m i) (F i N t-F i N 0)) →
      ∀ i, bounded (E i*(N:Int)^m i) ((N:Int)*D i N t)) :
    ∃ K : Nat, ∀ N : Nat, K ≤ N → ∀ t : Nat, t ≤ N → ∀ i,
      bounded ((E i+1)*(N:Int)^m i) (F i N t-F i N 0) := by
  obtain ⟨K,rem⟩ := common_rem l F D m tay
  refine ⟨K+1,?_⟩
  intro N hn
  have hp : 0 < (N:Int) := by omega
  let C := fun i => (E i+1)*(N:Int)^m i
  have pos (i) : 0 ≤ C i :=
    Int.mul_nonneg (by have := nn i; omega) (Int.pow_nonneg (Int.le_of_lt hp))
  have recover (t : Nat) (ht : t ≤ N) (i)
      (a : bounded ((t:Int)*C i) ((N:Int)*(F i N t-F i N 0))) :
      bounded (C i) (F i N t-F i N 0) := by
    rw [bounded_scaled_iff _ _ _ (Int.le_of_lt hp)] at a
    rw [bounded_iff]
    exact Int.le_of_mul_le_mul_left
      (Int.le_trans a (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ht) (pos i))) hp
  have aux (t : Nat) (ht : t ≤ N) : ∀ i,
      bounded ((t:Int)*C i) ((N:Int)*(F i N t-F i N 0)) := by
    induction t with
    | zero => simp [bounded]
    | succ t ih =>
      have box (i) : bounded (B i*(N:Int)^m i) (F i N t-F i N 0) := by
        rw [bounded_iff]
        exact Int.le_trans ((bounded_iff _ _).mp (recover t (by omega) i (ih (by omega) i)))
          (Int.mul_le_mul_of_nonneg_right (slack i) (Int.pow_nonneg (Int.le_of_lt hp)))
      intro i
      have a := step N t ht box i
      have b := rem N (by omega) i (all i) t ht
      have c := ih (by omega) i
      unfold bounded at a b c ⊢
      unfold delta at b
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      simp only [Int.mul_sub] at b c ⊢
      have eq : C i = E i*(N:Int)^m i + (N:Int)^m i := by unfold C; rw [Int.add_mul,Int.one_mul]
      omega
  exact fun t ht i => recover t ht i (aux t ht i)
end Minc.Grid
