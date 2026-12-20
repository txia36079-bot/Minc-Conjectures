import RawIdentity
import RawError
import RawPSD
import RawBounds

namespace Minc.Raw
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {e r : Int}

theorem mixed_identity (A : Matrix n) (u s : Fin n) (k : Nat) (x y : Fin n → Int) :
    (k:Int)^2*M A u s x (gram A y) = cost A u s x y + error A u s k x (gram A y) := by
  rw [error_eq,dot_gram,cost]
  omega

theorem global_identity (A : Matrix n) (u s : Fin n) (k : Nat) (hus : u ≠ s) :
    let z := rowDiff A u s
    cost A u s z z = (k:Int)^2*((k:Int)^2*gapNum A u s-(per A:Int)^2*rowEnergy A u s) -
      (k:Int)^2*error A u s k z z - error A u s k z (gram A z) := by
  intro z
  have a := error_eq A u s k z z
  rw [M_gap A u s hus, M_symm A u s (gram A z) z] at a
  have b := error_eq A u s k z (gram A z)
  rw [dot_gram] at b
  exact eliminate _ _ _ _ _ _ _ _ _ a b

def Controlled (A : Matrix n) (u s : Fin n) (k : Nat) (y : Fin n → Int) (E : Int) :=
  ∀ i, 0 < A u i ∨ 0 < A s i →
    -E ≤ residual A u s k i y ∧ residual A u s k i y ≤ E
theorem global_upper (hus : u ≠ s) (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 5000000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (le : r ≤ e) (band : InBand A r u s)
    (E F : Int) (he : 0 ≤ E) (hf : 0 ≤ F)
    (hz : Controlled A u s k (rowDiff A u s) E)
    (hb : Controlled A u s k (gram A (rowDiff A u s)) F) :
    let P := (per A:Int)
    let z := rowDiff A u s
    cost A u s z z ≤ (k:Int)^2*((k:Int)*k*r*r+(2*r+400000*e)*P*k) +
      (k:Int)^2*(2*k*E)+2*k*F := by
  intro P z
  rw [global_identity A u s k hus]
  have h := energy_excess hus hm hk hn budget nn width floor supp le band
  have hk2 : 0 ≤ (k:Int)^2 := by
    rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]
    exact Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  have a := Int.mul_le_mul_of_nonneg_left h hk2
  have b := Int.mul_le_mul_of_nonneg_left (error_bound A u s hm.1 z E he hz).1 hk2
  have c := (error_bound A u s hm.1 (gram A z) F hf hb).1
  rw [Int.mul_neg] at b
  rw [show (per A:Int)^2 = (per A:Int)*per A by
    rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]]
  unfold P
  unfold z at b c
  omega
end Minc.Raw
