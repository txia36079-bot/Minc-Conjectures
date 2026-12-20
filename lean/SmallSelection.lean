import GroupRows
import SmallSize
import ArbitraryScale
import ExtremeScale
import Compression
import SmallRadius

namespace Minc

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem small_selection_width (q M D W : Nat) (hq : 0 < q) (hM : 10^6 ≤ M) (hD : 1000 ≤ D) (hW : 1000 ≤ W) :
    ∃ C K : Nat, 500000000000000 ≤ C ∧ 4*W ≤ C ∧ 0 < K ∧ ∀ k n : Nat, K ≤ k → k ≤ n →
    ∀ A : Matrix n, LocalMinimum A k q → ∀ (u i : Fin n) (e : Int),
    0 < A u i → 0 < e → SupportBand A k e →
    ((k:Int)*minor A [u] [i] = (per A:Int)+e ∨ (k:Int)*minor A [u] [i] = (per A:Int)-e) →
    (per A:Int)^5 < 10^50*(k:Int)^2*e^5 → (C:Int)*e ≤ (per A:Int) →
    ∃ (ℓ : Nat) (h : Int) (X V : List (Fin n)), ∃ s ∈ V,
    u ∈ X ∧ 0 < ℓ ∧ q*(2*ℓ) ≤ k ∧ D*ℓ ≤ k ∧ 0 < h ∧ (D:Int)*h ≤ e ∧
    (M:Int)*per A*per A ≤ (ℓ:Int)*e*e ∧ (ℓ:Int)*e*e ≤ ((M:Int)+1)*per A*per A ∧
    e*e ≤ 10^18*gapNum A u s ∧ GroupRows A X V ℓ h e := by
  obtain ⟨C,hC,wc,radius⟩ := small_radius_width M D W (by omega) hD hW
  obtain ⟨K,hK,arb⟩ := arbitrary_scale (1000+2*(q+D)*(M+1))
  refine ⟨C,K+q*3+10^200,hC,wc,by omega,?_⟩
  intro k n hk hn A hm u i e hi he supp cell fifth bound
  have width : 500000000000000*e ≤ (per A:Int) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt he)) bound
  have kp := hm.overlap_lower (by omega) (by omega) u u
  rw [show overlapNum A u u = per A from (laplace_row A u).symm] at kp
  have hp : 0 < (per A:Int) := by omega
  have pp : 0 ≤ (per A:Int)^2 := Int.pow_nonneg (Int.le_of_lt hp)
  have sq (x : Int) : x^2=x*x := by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  have capP : (k:Int) ≤ (per A:Int)^2 := by
    rw [sq]
    have h := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ per A by omega) (Int.le_of_lt hp)
    rw [Int.one_mul] at h
    omega
  obtain ⟨sc,wide⟩ := extreme_scale k (per A) e (by omega) hp he (by omega) fifth
  have wide' : 10^8*(per A:Int)^2 ≤ (k:Int)*e^2 := by omega
  have floor : (per A:Int)*per A ≤ (k:Int)*(e*e) := by rw [← sq,← sq e]; omega
  obtain ⟨mass,big⟩ := arb k (per A) e (by omega) (by omega) he fifth capP
  have budget : 2*((q:Int)+D)*((M:Int)+1)*per A*per A ≤ (k:Int)*e*e := by
    rw [Int.mul_assoc _ _ (per A:Int), Int.mul_assoc (k:Int),← sq,← sq e]
    apply Int.le_trans _ mass
    apply Int.mul_le_mul_of_nonneg_right _ pp
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,show ((2:Nat):Int)=2 from rfl]
    omega
  obtain ⟨v,j,cap⟩ := Raw.max_entry A i
  have entry := support_entry hm (by omega) hn (by omega) (Int.le_of_lt he) (by omega) floor supp v j
  have mm : (A v j:Int)*per A*per A ≤ 4000000*(k:Int)*e*e := by
    rw [show (4000000:Int)=400*100*100 by decide]
    calc
      _ = (per A:Int)*per A*A v j := by ac_rfl
      _ ≤ 400*(k:Int)*(100*e)*(100*e) := entry
      _ = _ := by ac_rfl
  obtain ⟨ℓ,pos,lo,up,size,cost⟩ := small_size (per A) e M (A v j) k (q+D) hp he (by omega)
    (by omega) (Nat.lt_of_lt_of_le hi (cap u i)) (by omega) (by omega) mm (by rw [Int.natCast_add]; exact budget)
  obtain ⟨L,hl,lower,short⟩ := radius (per A) e hp he (per_le_square hm (by omega) (by omega) floor) bound
  let N := 8000000*(M+1)
  let H := 6*(L:Int)*N
  have hH : 0 ≤ H := Int.mul_nonneg (by omega) (Int.ofNat_nonneg N)
  change (D:Int)*(2*H+L) ≤ e at short
  have sh : 1000*H ≤ e := Int.le_trans
    (Int.mul_le_mul (by omega) (by omega) hH (Int.ofNat_nonneg D)) short
  have large : 10^6*(per A:Int)^2 ≤ (ℓ:Int)*e*e := by
    rw [Int.mul_assoc (M:Int),← sq] at lo
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) pp) lo
  obtain ⟨X,V,s,sv,ux,gap,group⟩ := small_groups hm (by omega) hn (by omega) (by omega)
    width floor supp cap L hl lower N ℓ (by unfold N; omega) pos large wide' size sh hi sc cell
  rw [Nat.add_mul,Nat.mul_left_comm q,Nat.mul_left_comm D] at cost
  exact ⟨ℓ,2*H+L,X,V,s,sv,ux,pos,by rw [Nat.mul_left_comm q]; omega,by omega,by omega,short,lo,up,gap,group⟩

theorem small_selection (q M D : Nat) (hq : 0 < q) (hM : 10^6 ≤ M) (hD : 1000 ≤ D) :
    ∃ C K : Nat, 500000000000000 ≤ C ∧ 0 < K ∧ ∀ k n : Nat, K ≤ k → k ≤ n →
    ∀ A : Matrix n, LocalMinimum A k q → ∀ (u i : Fin n) (e : Int),
    0 < A u i → 0 < e → SupportBand A k e →
    ((k:Int)*minor A [u] [i] = (per A:Int)+e ∨ (k:Int)*minor A [u] [i] = (per A:Int)-e) →
    (per A:Int)^5 < 10^50*(k:Int)^2*e^5 → (C:Int)*e ≤ (per A:Int) →
    ∃ (ℓ : Nat) (h : Int) (X V : List (Fin n)), ∃ s ∈ V,
    u ∈ X ∧ 0 < ℓ ∧ q*(2*ℓ) ≤ k ∧ D*ℓ ≤ k ∧ 0 < h ∧ (D:Int)*h ≤ e ∧
    (M:Int)*per A*per A ≤ (ℓ:Int)*e*e ∧ (ℓ:Int)*e*e ≤ ((M:Int)+1)*per A*per A ∧
    e*e ≤ 10^18*gapNum A u s ∧ GroupRows A X V ℓ h e := by
  obtain ⟨C,K,hC,_,hK,s⟩ := small_selection_width q M D 1000 hq hM hD (by decide)
  exact ⟨C,K,hC,hK,s⟩

end Minc
