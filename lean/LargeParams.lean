import Std

namespace Minc

/-- Integer division loses at most a factor two once a full block fits. -/
private theorem large_div (x y : Int) (hy : 0 < y) (h : y ≤ x) :
    0 < x/y ∧ y*(x/y) ≤ x ∧ x ≤ 2*y*(x/y) := by
  have r := Int.emod_add_ediv x y
  have a := Int.emod_nonneg x (show y ≠ 0 by omega)
  have b := Int.emod_lt_of_pos x hy
  by_cases z : x/y ≤ 0
  · have t := Int.mul_le_mul_of_nonneg_left z (Int.le_of_lt hy)
    rw [Int.mul_zero] at t
    omega
  · have t := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x/y by omega) (Int.le_of_lt hy)
    rw [Int.mul_one] at t
    rw [Int.mul_assoc 2]
    omega

private theorem large_count (C M P r : Int) (hm : 0 ≤ M) (hp : 0 < P) (_hr : 0 < r)
    (lo : P ≤ 200*C*r) (hi : 100*C*r ≤ P) :
    M*P*P ≤ M*(200*C)^2*(310*r)*(310*r) ∧
    M*(200*C)^2*(310*r)*(310*r) ≤ 400000*M*P*P := by
  have h : 200*C*r ≤ 2*P := by
    rw [Int.mul_assoc 100] at hi
    rw [Int.mul_assoc 200]
    omega
  have bot := Int.mul_le_mul_of_nonneg_left
    (Int.mul_self_le_mul_self (Int.le_of_lt hp) lo) hm
  have top := Int.mul_le_mul_of_nonneg_left
    (Int.mul_self_le_mul_self (Int.le_trans (Int.le_of_lt hp) lo) h) hm
  have nn := Int.mul_nonneg hm (Int.le_of_lt (Int.mul_pos hp hp))
  have mid : M*(200*C)^2*(310*r)*(310*r) =
      96100*(M*(200*C*r*(200*C*r))) := by
    rw [show (96100:Int) = 310*310 by rfl]
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
    ac_rfl
  rw [show M*(2*P*(2*P)) = 4*(M*(P*P)) by rw [show (4:Int)=2*2 by rfl]; ac_rfl] at top
  rw [mid,Int.mul_assoc M P P,show 400000*M*P*P = 400000*(M*(P*P)) by ac_rfl]
  omega

private theorem large_int (C M D k P b : Int)
    (hc : 500000000000000 ≤ C) (hm : 10^6 ≤ M) (hd : 1000 ≤ D)
    (k₁ : 200*C*D ≤ k) (k₂ : 10^6*(200*C)^2 ≤ k)
    (kp : k ≤ P) (pb : P ≤ C*b) :
    ∃ r h : Int, 0<h ∧
      100*(M*(200*C)^2)*P ≤ (100*(M*(200*C)^2)*(200*C)*(2*D))*h ∧
      D*h ≤ r ∧ 0<r ∧ 100*r ≤ b ∧ 100*C*r ≤ P ∧ P ≤ 200*C*r ∧ P ≤ k*r ∧
      10^6*P^2 ≤ k*r^2 ∧ M*P*P ≤ M*(200*C)^2*(310*r)*(310*r) ∧
      M*(200*C)^2*(310*r)*(310*r) ≤ 400000*M*P*P := by
  have pc : 0 < 200*C := by omega
  have kg : 200*C ≤ k := by
    have t := Int.mul_le_mul_of_nonneg_left (show 1 ≤ D by omega) (Int.le_of_lt pc)
    rw [Int.mul_one] at t
    omega
  have hp : 0 < P := by omega
  let r := P/(100*C)
  obtain ⟨pr, hi, lo⟩ := large_div P (100*C) (by omega) (by omega)
  rw [← Int.mul_assoc 2 100 C, show (2:Int)*100=200 by rfl] at lo
  have dr : D ≤ r := by
    apply Int.le_of_mul_le_mul_left _ pc
    exact Int.le_trans k₁ (Int.le_trans kp lo)
  let h := r/D
  obtain ⟨ph, hh, rh⟩ := large_div r D (by omega) dr
  have mm : 0 ≤ M := Int.le_trans (by decide) hm
  refine ⟨r,h,ph,?_,hh,pr,?_,hi,lo,?_,?_,large_count C M P r mm hp pr lo hi⟩
  · have lower := Int.le_trans lo (Int.mul_le_mul_of_nonneg_left rh (Int.le_of_lt pc))
    rw [Int.mul_assoc _ (2*D) h,Int.mul_assoc _ (200*C)]
    exact Int.mul_le_mul_of_nonneg_left lower
      (Int.mul_nonneg (by decide) (Int.mul_nonneg mm (Int.pow_nonneg (Int.le_of_lt pc))))
  · apply Int.le_of_mul_le_mul_left _ (show 0 < C by omega)
    rw [← Int.mul_assoc,Int.mul_comm C 100]
    exact Int.le_trans hi pb
  · exact Int.le_trans lo (Int.mul_le_mul_of_nonneg_right kg (Int.le_of_lt pr))
  · have sq : P^2 ≤ (200*C)^2*r^2 := by
      rw [show (200*C)^2*r^2 = 200*C*r*(200*C*r) by
        simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl]
      rw [show P^2 = P*P by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]]
      exact Int.mul_self_le_mul_self (Int.le_of_lt hp) lo
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left sq (by decide))
    rw [← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right k₂ (Int.pow_nonneg (Int.le_of_lt pr))

/-- All row counts and step denominators can be fixed before choosing k.
The two radii are obtained by integer division after P is known. -/
theorem large_params_core (C M D q : Nat) (hc : 500000000000000 ≤ C)
    (hm : 10^6 ≤ M) (hd : 1000 ≤ D) :
    ∃ K : Nat, 0 < K ∧ ∀ (k : Nat) (P b : Int), K ≤ k → (k:Int) ≤ P → P ≤ (C:Int)*b →
      ∃ (ℓ d : Nat) (r h : Int),
        0 < ℓ ∧ q*(2*ℓ) ≤ k ∧ D*ℓ ≤ k ∧ 2*d*d ≤ k ∧ 8*ℓ ≤ d ∧
        0 < h ∧ 100*(ℓ:Int)*P ≤ (d:Int)*h ∧ (D:Int)*h ≤ r ∧
        0 < r ∧ 100*r ≤ b ∧ 100*(C:Int)*r ≤ P ∧ P ≤ 200*(C:Int)*r ∧ P ≤ (k:Int)*r ∧
        10^6*P^2 ≤ (k:Int)*r^2 ∧ (M:Int)*P*P ≤ (ℓ:Int)*(310*r)*(310*r) ∧
        (ℓ:Int)*(310*r)*(310*r) ≤ 400000*(M:Int)*P*P := by
  let ℓ := M*(200*C)^2
  let d := 100*ℓ*(200*C)*(2*D)
  let K := 1 + q*(2*ℓ) + D*ℓ + 2*d*d + 200*C*D + 10^6*(200*C)^2
  refine ⟨K,by unfold K; omega,?_⟩
  intro k P b large kp pb
  unfold K at large
  have kc : 200*C*D ≤ k := by omega
  have km : 10^6*(200*C)^2 ≤ k := by omega
  have kci := Int.ofNat_le.mpr kc
  have kmi := Int.ofNat_le.mpr km
  simp only [Int.natCast_mul,Int.natCast_pow] at kci kmi
  have vals := large_int C M D k P b (by omega) (by rw [show (10:Int)^6 = 1000000 by decide]; omega)
    (by omega) kci kmi kp pb
  obtain ⟨r,h,pr,other⟩ := vals
  have pl : 0 < ℓ := Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) hm)
    (Nat.pow_pos (by omega))
  have len : 8*ℓ ≤ d := by
    have p := Nat.mul_le_mul_left (100*ℓ) (show 1 ≤ 200*C by omega)
    have t := Nat.mul_le_mul_left (100*ℓ*(200*C)) (show 1 ≤ 2*D by omega)
    rw [Nat.mul_one] at p t
    unfold d
    omega
  refine ⟨ℓ,d,r,h,pl,by omega,by omega,by omega,len,pr,?_⟩
  simpa only [d,ℓ,Int.natCast_mul,Int.natCast_pow,
    show ((100:Nat):Int) = 100 from rfl,show ((200:Nat):Int) = 200 from rfl,
    show ((2:Nat):Int) = 2 from rfl] using other

theorem large_params (C M D q : Nat) (hc : 500000000000000 ≤ C)
    (hm : 10^6 ≤ M) (hd : 1000 ≤ D) :
    ∃ K : Nat, 0 < K ∧ ∀ (k : Nat) (P b : Int), K ≤ k → (k:Int) ≤ P → P ≤ (C:Int)*b →
      ∃ (ℓ d : Nat) (r h : Int),
        0 < ℓ ∧ q*(2*ℓ) ≤ k ∧ D*ℓ ≤ k ∧ 2*d*d ≤ k ∧ 8*ℓ ≤ d ∧
        0 < h ∧ 100*(ℓ:Int)*P ≤ (d:Int)*h ∧ (D:Int)*h ≤ r ∧
        0 < r ∧ 100*r ≤ b ∧ 310000*r ≤ P ∧ P ≤ 200*(C:Int)*r ∧ P ≤ (k:Int)*r ∧
        10^6*P^2 ≤ (k:Int)*r^2 ∧ (M:Int)*P*P ≤ (ℓ:Int)*(310*r)*(310*r) ∧
        (ℓ:Int)*(310*r)*(310*r) ≤ 400000*(M:Int)*P*P := by
  obtain ⟨K,pK,choose⟩ := large_params_core C M D q hc hm hd
  refine ⟨K,pK,?_⟩
  intro k P b hk kp pb
  obtain ⟨ℓ,d,r,h,pℓ,cost,cap,sq,dl,ph,lh,dh,pr,rb,wide,rest⟩ := choose k P b hk kp pb
  exact ⟨ℓ,d,r,h,pℓ,cost,cap,sq,dl,ph,lh,dh,pr,rb,
    Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt pr)) wide,rest⟩

end Minc
