import RawControl
import GramEntries
import GramZ
import GramH

namespace Minc.Raw
variable {n k q : Nat} {A : Matrix n} {u s i a : Fin n} {e r : Int}

theorem test_norm (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (ci : ColumnClose A e u s i) (ca : ColumnClose A e u s a) :
    M A u s (gram A (test i a)) (gram A (test i a)) ≤
      (80000*(k:Int)*e)*(80000*(k:Int)*e) := by
  have l := column_cost hus hm hk budget nn width floor supp ci
  have r := column_cost hus hm hk budget nn width floor supp ca
  have h := test_triangle A u s hm hk budget hus i a
  rw [show (80000*(k:Int)*e)*(80000*(k:Int)*e) = 4*(1600000000*(k:Int)*k*e*e) by
    rw [show (1600000000:Int) = 40000*40000 by decide,
        show (80000:Int)=2*40000 by decide,show (4:Int)=2*2 by decide]; ac_rfl]
  omega

set_option maxHeartbeats 600000 in
theorem controlled_rigidity (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (le : r ≤ e) (band : InBand A r u s)
    (hi : 2 ≤ A u i) (hs : A s i = 0)
    (small : 100000*(k:Int)*r*e ≤ (per A:Int)^2)
    (l E : Int) (hl : 0 ≤ l) (cap : ∀ t j, (A t j:Int) ≤ l)
    (he : 0 ≤ E) (err : baseError (per A) k e l ≤ (per A:Int)*E)
    (size : 16*E ≤ (per A:Int)^2)
    (product : 128*globalBudget (per A) k e r E ((k:Int)*k*E)*testBudget k e ≤
      ((k:Int)^2*(per A:Int)^2)^2) : False := by
  have band' : InBand A e u s := by unfold InBand at *; omega
  have near := near_of_band hus hm hk budget nn width floor band'
  have h := control hus hm hk hn budget nn width floor supp near
  have pk := Int.ofNat_nonneg k
  have pk2 := Int.mul_nonneg pk pk
  have size2 : 16*(k:Int)*((k:Int)*E) ≤ (k:Int)^2*(per A:Int)^2 := by
    have eq := Int.mul_le_mul_of_nonneg_left size pk2
    rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]
    rw [show 16*(k:Int)*((k:Int)*E) = (k:Int)*k*(16*E) by ac_rfl]
    exact eq
  apply rigidity hus hm hk hn budget nn width floor supp le band hi hs small E
    ((k:Int)*k*E) ((k:Int)*E) he (Int.mul_nonneg pk2 he) (Int.mul_nonneg pk he) size size2 product
  · have hz := row_h_diff hus band'
    have ge := gap_scale hm budget hus nn (by omega) floor band'
    rw [← Int.one_mul E]
    apply h _ l 1 E hl (by decide) err
    · rw [M_gap A u s hus]
      exact Int.le_trans ge (Int.mul_le_mul (by omega) (by omega) (by omega) (by omega))
    · omega
    · intro j
      have := row_entry_bound hm.1 l hl cap u s j
      omega
  · apply h _ l ((k:Int)*k) E hl pk2 err
    · simpa only [Int.mul_assoc] using gram_z hus hm hk budget nn width floor supp near
    · simpa only [Int.mul_assoc] using gram_h_diff hus hm hk budget nn width floor supp near
    · intro j
      simpa only [Int.mul_assoc] using gram_row_entry hm.1 l hl cap u s j
  · intro a ha
    have li : 0 < A u i ∨ 0 < A s i := .inl (by omega)
    have la : 0 < A u a ∨ 0 < A s a := .inr (by omega)
    exact h _ l k E hl pk err (test_norm hus hm hk budget nn width floor supp (near i li) (near a la))
      (gram_h_test hus hm hk budget nn width floor supp near i a li la)
      (gram_test_entry hm.1 l hl cap i a)
end Minc.Raw
