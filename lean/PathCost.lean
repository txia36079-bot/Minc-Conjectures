import PathReduction
namespace Minc.Path
open Grid

theorem path_cost (P K T L m e z N R E H : Int)
    (hp : 0 < P) (he : 0 ≤ e) (ht : 0 ≤ T) (hm : 0 ≤ m) (hr : 0 ≤ R)
    (large : 12*T*K ≤ L) (small : L*m*e*e ≤ P*P) (tiny : L*e ≤ P)
    (out : P*P*z*N*E ≤ K*R*e*e) (missing : P*z*N*H ≤ K*R*e) :
    2*T*N*(2*z*(m*E+2*H)) ≤ R := by
  have pp := Int.mul_pos hp hp
  have a : 12*(P*P*(T*N*z*(m*E))) ≤ P*P*R := by
    calc
      _ = 12*T*m*(P*P*z*N*E) := by ac_rfl
      _ ≤ 12*T*m*(K*R*e*e) := Int.mul_le_mul_of_nonneg_left out
        (Int.mul_nonneg (Int.mul_nonneg (by decide) ht) hm)
      _ = (12*T*K)*(m*(e*e)*R) := by ac_rfl
      _ ≤ L*(m*(e*e)*R) := Int.mul_le_mul_of_nonneg_right large
        (Int.mul_nonneg (Int.mul_nonneg hm (Int.mul_nonneg he he)) hr)
      _ = L*m*e*e*R := by ac_rfl
      _ ≤ _ := Int.mul_le_mul_of_nonneg_right small hr
  have b : 12*(P*P*(T*N*z*H)) ≤ P*P*R := by
    calc
      _ = 12*T*P*(P*z*N*H) := by ac_rfl
      _ ≤ 12*T*P*(K*R*e) := Int.mul_le_mul_of_nonneg_left missing
        (Int.mul_nonneg (Int.mul_nonneg (by decide) ht) (Int.le_of_lt hp))
      _ = 12*T*K*(e*P*R) := by ac_rfl
      _ ≤ L*(e*P*R) := Int.mul_le_mul_of_nonneg_right large
        (Int.mul_nonneg (Int.mul_nonneg he (Int.le_of_lt hp)) hr)
      _ = L*e*P*R := by ac_rfl
      _ ≤ _ := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_right tiny (Int.le_of_lt hp)) hr
  apply Int.le_of_mul_le_mul_left _ pp
  rw [Int.mul_add,Int.mul_add,Int.mul_add,
    show P*P*(2*T*N*(2*z*(m*E))) = 4*(P*P*(T*N*z*(m*E))) by
      rw [show (4:Int)=2*2 by decide]; ac_rfl,
    show P*P*(2*T*N*(2*z*(2*H))) = 8*(P*P*(T*N*z*H)) by
      rw [show (8:Int)=2*2*2 by decide]; ac_rfl]
  omega

variable {n k q ℓ W : Nat} {A B : Matrix n} {U V : List (Fin n)}
  {e r L T K c : Int}

def pathFactor (A : Matrix n) : Index n → Int
  | .form _ _ _ _ => per A
  | _ => 1

def Errors (A B : Matrix n) (U V : List (Fin n)) (e r c K : Int) (N : Nat) : Prop :=
  ∀ i, valid (U++V) i →
    let R := scale A U V e r i * c^degree i
    let P := (per A:Int)
    let z := pathFactor A i
    ∃ E H : Int, 0 ≤ E ∧ 0 ≤ H ∧ P*P*z*N*E ≤ K*R*e*e ∧ P*z*N*H ≤ K*R*e ∧
      reference A B U E H i ∧ reference A B V E H i

theorem Conditions.step (h : Conditions A U V k q ℓ W e r L)
    (ht : 0 ≤ T) (large : 12*T*K ≤ L) (hc : 0 ≤ c) (N : Nat)
    (err : Errors A B U V e r c K N) : SmallStep A B U V e r T c N := by
  intro i hi
  obtain ⟨E,H,pe,ph,out,miss,left,right⟩ := err i hi
  let g := h.groups
  have b := path_variation A B U V g.distinct ℓ g.left_size g.right_size E H pe ph i left right
  have z : changeBound A ℓ E H i ≤ 2*pathFactor A i*((ℓ:Int)*E+2*H) := by
    cases i <;> simp only [changeBound,pathFactor,Int.mul_one,Int.mul_add,Int.mul_assoc] <;> omega
  have a := path_cost (per A) K T L ℓ e (pathFactor A i) N (scale A U V e r i*c^degree i)
    E H (Int.ofNat_pos.mpr h.hp) (Int.le_of_lt h.positive) ht (Int.ofNat_nonneg _)
    (Int.mul_nonneg (Int.le_of_lt (scale_pos A U V h.hp h.positive h.pr i)) (Int.pow_nonneg hc))
    large h.small (by have := h.cap; have := h.separation; have := h.pr; omega) out miss
  have p := Int.mul_nonneg (Int.mul_nonneg (show (0:Int)≤2 by decide) ht) (Int.ofNat_nonneg N)
  exact (bounded_scaled_iff _ _ _ p).mpr (Int.le_trans
    (Int.mul_le_mul_of_nonneg_left (Int.le_trans ((bounded_iff _ _).mp b) z) p) a)

def ErrorEstimate (W : Nat) : Prop :=
  ∃ K : Nat, ∀ T : Nat, 1000 ≤ T →
    ∀ {n k q ℓ : Nat} {A : Matrix n} {U V : List (Fin n)} {e r L : Int},
    12*(T:Int)*K ≤ L → Conditions A U V k q ℓ W e r L → ∀ N t : Nat, t < N →
    Drift A (meanPath A U V N t) U V e r T ((N:Int)*U.length) →
    Errors A (meanPath A U V N t) U V e r ((N:Int)*U.length) K N

theorem step_of_errors (err : ErrorEstimate W) : StepEstimate W := by
  obtain ⟨K,h⟩ := err
  intro T ht
  refine ⟨1000+12*T*K,by omega,?_⟩
  intro n k q ℓ A U V e r L large cond N t hn drift
  have big : 12*(T:Int)*K ≤ L := by
    simp only [Int.natCast_add,Int.natCast_mul,show ((12:Nat):Int) = 12 from rfl] at large
    omega
  exact cond.step (Int.ofNat_nonneg _) big
    (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)) N
    (h T ht big cond N t hn drift)

theorem of_errors (hw : 1000 ≤ W) (err : ErrorEstimate W) (drop : EndpointDrop W) :
    SparseDescent ∧ LargeDegree := of_path hw (step_of_errors err) drop
end Minc.Path
