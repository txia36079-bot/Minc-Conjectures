import Std

namespace Minc

private theorem first_multiple (x y : Int) (hx : 0 < x) (n : Nat)
    (bound : x ≤ (n:Int)*y) :
    ∃ r : Nat, 0 < r ∧ x ≤ (r:Int)*y ∧ (r:Int)*y ≤ x+y := by
  induction n with
  | zero =>
    simp at bound
    omega
  | succ n ih =>
    by_cases h : x ≤ (n:Int)*y
    · exact ih h
    refine ⟨n+1,Nat.succ_pos _,bound,?_⟩
    rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

/-- Round the target group size M P² / b² up and retain both the
band-packing and local-minimality budgets. -/
theorem small_size (P b : Int) (M m k q : Nat)
    (hp : 0 < P) (hb : 0 < b) (le : b ≤ P)
    (hM : 0 < M) (_hm : 0 < m) (_hk : 0 < k) (_hq : 0 < q)
    (cap : (m:Int)*P*P ≤ 4000000*(k:Int)*b*b)
    (budget : 2*(q:Int)*((M:Int)+1)*P*P ≤ (k:Int)*b*b) :
    ∃ ℓ : Nat, 0 < ℓ ∧ (M:Int)*P*P ≤ (ℓ:Int)*b*b ∧ (ℓ:Int)*b*b ≤ ((M:Int)+1)*P*P ∧
      2*m*ℓ ≤ k*(8000000*(M+1)) ∧ q*(2*ℓ) ≤ k := by
  have bb := Int.mul_pos hb hb
  have ss := Int.mul_le_mul le le (Int.le_of_lt hb) (Int.le_of_lt hp)
  have target := Int.mul_pos (Int.mul_pos (Int.ofNat_pos.mpr hM) hp) hp
  have top : (M:Int)*P*P ≤ (((M:Int)*P*P).toNat:Int)*(b*b) := by
    rw [Int.toNat_of_nonneg (Int.le_of_lt target)]
    simpa only [Int.mul_one] using
      Int.mul_le_mul_of_nonneg_left (show 1 ≤ b*b by omega) (Int.le_of_lt target)
  obtain ⟨ℓ,pos,lo,hi⟩ := first_multiple _ _ target _ top
  rw [← Int.mul_assoc] at lo hi
  have ub : (ℓ:Int)*b*b ≤ ((M:Int)+1)*P*P := by
    rw [Int.add_mul,Int.add_mul,Int.one_mul]
    omega
  refine ⟨ℓ,pos,lo,ub,?_,?_⟩
  · apply Int.ofNat_le.mp
    simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one,
      show ((2:Nat):Int) = 2 from rfl,show ((8000000:Nat):Int) = 8000000 from rfl]
    apply Int.le_of_mul_le_mul_right _ bb
    calc
      _ = 2*(m:Int)*((ℓ:Int)*b*b) := by ac_rfl
      _ ≤ 2*(m:Int)*(((M:Int)+1)*P*P) :=
        Int.mul_le_mul_of_nonneg_left ub (Int.mul_nonneg (by decide) (Int.ofNat_nonneg m))
      _ = 2*((M:Int)+1)*((m:Int)*P*P) := by ac_rfl
      _ ≤ 2*((M:Int)+1)*(4000000*(k:Int)*b*b) :=
        Int.mul_le_mul_of_nonneg_left cap (by omega)
      _ = _ := by rw [show (8000000:Int) = 2*4000000 by decide]; ac_rfl
  · apply Int.ofNat_le.mp
    simp only [Int.natCast_mul,show ((2:Nat):Int) = 2 from rfl]
    apply Int.le_of_mul_le_mul_right _ bb
    calc
      _ = 2*(q:Int)*((ℓ:Int)*b*b) := by ac_rfl
      _ ≤ 2*(q:Int)*(((M:Int)+1)*P*P) :=
        Int.mul_le_mul_of_nonneg_left ub (Int.mul_nonneg (by decide) (Int.ofNat_nonneg q))
      _ = 2*(q:Int)*((M:Int)+1)*P*P := by ac_rfl
      _ ≤ (k:Int)*b*b := budget
      _ = _ := Int.mul_assoc _ _ _

end Minc
