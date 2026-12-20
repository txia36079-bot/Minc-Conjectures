import FloorScale

namespace Minc

/-- Choose a path tolerance large enough for the integer floor, while
leaving room both for the radius and for the total squared error. -/
theorem path_floor (M T : Nat) (hm : 0 < M) (ht : 1000 ≤ T) :
    ∃ D : Nat, 1000 ≤ D ∧ ∀ (k ℓ : Nat), 0 < k → 0 < ℓ → D*ℓ ≤ k →
      ∀ P h r : Int, 0 < P → 0 < h → 0 < r → (k:Int) ≤ P → (D:Int)*h ≤ r →
        (M:Int)*P*P ≤ (ℓ:Int)*r*r → (ℓ:Int)*r*r ≤ 400000*(M:Int)*P*P →
        ∃ e : Int, 0 < e ∧ h ≤ e ∧ P*P ≤ (k:Int)*(e*e) ∧ (T:Int)*e ≤ r ∧
          (T:Int)*ℓ*e*e ≤ P*P := by
  let D := 1000 + T + 4*T*T + 400000*M*T
  refine ⟨D,by unfold D; omega,?_⟩
  intro k ℓ pk pl size P h r hp ph pr kp rad lo hi
  have d₁ := Int.ofNat_le.mpr (show T ≤ D by unfold D; omega)
  have d₂ := Int.ofNat_le.mpr (show 4*T*T ≤ D by unfold D; omega)
  have d₃ := Int.ofNat_le.mpr (show 400000*M*T ≤ D by unfold D; omega)
  have sz := Int.ofNat_le.mpr size
  simp only [Int.natCast_mul,show ((4:Nat):Int) = 4 from rfl,
    show ((400000:Nat):Int) = 400000 from rfl] at d₂ d₃ sz
  have t0 := Int.ofNat_nonneg T
  have m1 : 1 ≤ (M:Int) := by omega
  have pl' := Int.ofNat_pos.mpr pl
  have pp := Int.mul_pos hp hp
  obtain ⟨x,px,fl,upper⟩ := floor_scale k P (Int.ofNat_pos.mpr pk) hp kp
  have xrad : (T:Int)*x ≤ r := by
    have small := Int.le_trans (Int.mul_le_mul_of_nonneg_right d₂ (Int.le_of_lt pl')) sz
    have l := Int.le_trans (Int.mul_le_mul_of_nonneg_right small
      (Int.le_of_lt (Int.mul_pos px px))) upper
    have a := Int.mul_le_mul_of_nonneg_right m1 (Int.le_of_lt pp)
    rw [Int.one_mul] at a
    rw [Int.mul_assoc (M:Int),Int.mul_assoc (ℓ:Int)] at lo
    have p : P*P ≤ (ℓ:Int)*(r*r) := Int.le_trans a lo
    have sq : (T:Int)*x*(T*x) ≤ r*r := by
      apply Int.le_of_mul_le_mul_left _ pl'
      rw [show 4*(T:Int)*T*ℓ*(x*x) = 4*((ℓ:Int)*(T*x*(T*x))) by ac_rfl] at l
      omega
    apply Int.le_of_not_gt
    intro bad
    have a := Int.mul_lt_mul_of_pos_left bad (Int.lt_trans pr bad)
    have b := Int.mul_lt_mul_of_pos_right bad pr
    omega
  let e := max h x
  have he : h ≤ e := by unfold e; omega
  have xe : x ≤ e := by unfold e; omega
  have pe := Int.lt_of_lt_of_le ph he
  refine ⟨e,pe,he,Int.le_trans fl (Int.mul_le_mul_of_nonneg_left
    (Int.mul_self_le_mul_self (Int.le_of_lt px) xe) (Int.ofNat_nonneg k)),?_,?_⟩
  · by_cases le : h ≤ x
    · rw [show e = x by unfold e; omega]; exact xrad
    · rw [show e = h by unfold e; omega]
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right d₁ (Int.le_of_lt ph)) rad
  by_cases le : h ≤ x
  · rw [show e = x by unfold e; omega]
    have mult := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (T:Int) by omega)
      (show 0 ≤ 4*(T:Int) by omega)
    rw [Int.mul_one] at mult
    have small := Int.le_trans
      (Int.mul_le_mul_of_nonneg_right (Int.le_trans mult d₂) (Int.le_of_lt pl')) sz
    have l := Int.le_trans (Int.mul_le_mul_of_nonneg_right small
      (Int.le_of_lt (Int.mul_pos px px))) upper
    rw [show 4*(T:Int)*ℓ*(x*x) = 4*((T:Int)*ℓ*x*x) by ac_rfl] at l
    omega
  · rw [show e = h by unfold e; omega]
    have cap := Int.le_trans (Int.mul_le_mul_of_nonneg_right d₃ (Int.le_of_lt ph)) rad
    have one : h ≤ r := by
      have a := Int.mul_le_mul_of_nonneg_right
        (show 1 ≤ (D:Int) by omega) (Int.le_of_lt ph)
      rw [Int.one_mul] at a
      omega
    have sq := Int.mul_le_mul cap one (Int.le_of_lt ph) (Int.le_of_lt pr)
    apply Int.le_of_mul_le_mul_left _ (show 0 < 400000*(M:Int) by omega)
    rw [show 400000*(M:Int)*(T*ℓ*h*h) = (ℓ:Int)*(400000*M*T*h*h) by ac_rfl]
    rw [Int.mul_assoc (ℓ:Int), Int.mul_assoc (400000*(M:Int))] at hi
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left sq (Int.le_of_lt pl')) hi

end Minc
