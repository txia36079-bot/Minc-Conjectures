import SupportEntry

namespace Minc
variable {n k q : Nat} {A : Matrix n} {e : Int}

/-- In the working band of width m, one entry costs at most 4km²
at scale P². Summing two entries and using 8m ≤ P gives the first bound. -/
theorem entry_mass_bound (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (u s i : Fin n) :
    let m := 1000*e
    let P := (per A:Int)
    P*((A u i:Int)+A s i) ≤ (k:Int)*m ∧ P*P*(A s i:Int) ≤ 4*(k:Int)*m*m := by
  intro m P
  have single (v : Fin n) : P*P*A v i ≤ 4*(k:Int)*m*m := by
    have h := support_entry hm hk hn budget nn width floor supp v i
    have eq : 400*(k:Int)*(100*e)*(100*e) = 4*(k:Int)*m*m := by
      unfold m
      rw [show (400:Int) = 4*10*10 by decide,show (1000:Int) = 10*100 by decide]
      ac_rfl
    rw [eq] at h; exact h
  refine ⟨?_, single s⟩
  have hp : 0 < P := Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))
  have le : 8*m ≤ P := by unfold m P; omega
  apply Int.le_of_mul_le_mul_left _ hp
  rw [← Int.mul_assoc,Int.mul_add]
  apply Int.le_trans (Int.add_le_add (single u) (single s))
  have comp := Int.mul_le_mul_of_nonneg_right le
    (Int.mul_nonneg (Int.ofNat_nonneg k) (show 0 ≤ m by unfold m; omega))
  rw [show 8*m*((k:Int)*m) = 8*((k:Int)*m*m) by ac_rfl] at comp
  rw [Int.mul_assoc 4,Int.mul_assoc 4]
  omega

end Minc
