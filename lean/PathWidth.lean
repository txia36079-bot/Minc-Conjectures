import LargeParams
import SmallSelection

namespace Minc

theorem large_params_width (C M D q W : Nat) (hc : 500000000000000 ≤ C)
    (hm : 10^6 ≤ M) (hd : 1000 ≤ D) (_hw : 1000 ≤ W) (wc : 4*W ≤ C) :
    ∃ K : Nat, 0 < K ∧ ∀ (k : Nat) (P b : Int), K ≤ k → (k:Int) ≤ P → P ≤ (C:Int)*b →
      ∃ (ℓ d : Nat) (r h : Int),
        0 < ℓ ∧ q*(2*ℓ) ≤ k ∧ D*ℓ ≤ k ∧ 2*d*d ≤ k ∧ 8*ℓ ≤ d ∧
        0 < h ∧ 100*(ℓ:Int)*P ≤ (d:Int)*h ∧ (D:Int)*h ≤ r ∧
        0 < r ∧ 100*r ≤ b ∧ 310*(W:Int)*r ≤ P ∧ P ≤ 200*(C:Int)*r ∧ P ≤ (k:Int)*r ∧
        10^6*P^2 ≤ (k:Int)*r^2 ∧ (M:Int)*P*P ≤ (ℓ:Int)*(310*r)*(310*r) ∧
        (ℓ:Int)*(310*r)*(310*r) ≤ 400000*(M:Int)*P*P := by
  obtain ⟨K,pK,choose⟩ := large_params_core C M D q hc hm hd
  refine ⟨K,pK,?_⟩
  intro k P b hk kp pb
  obtain ⟨ℓ,d,r,h,pℓ,cost,cap,sq,dl,ph,lh,dh,pr,rb,wide,rest⟩ := choose k P b hk kp pb
  exact ⟨ℓ,d,r,h,pℓ,cost,cap,sq,dl,ph,lh,dh,pr,rb,
    Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt pr)) wide,rest⟩

end Minc
