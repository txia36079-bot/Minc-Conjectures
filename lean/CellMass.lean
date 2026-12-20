import SupportEntry
namespace Minc
variable {n k q : Nat} {A : Matrix n} {e : Int}

theorem cell_mass (hm : LocalMinimum A k q) (hk : 2 ≤ k) (hn : k ≤ n)
    (budget : q*3 ≤ k) (nn : 0 ≤ e) (width : 500000000000*e ≤ (per A : Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e)) (supp : SupportBand A k e)
    (u i : Fin n) :
    (per A:Int)*((minor A [u] [i]:Int)*A u i) ≤ 8*(1000*e)*(1000*e) := by
  by_cases h : 0 < A u i
  · have hc := supp u i h
    have cap : (k:Int)*minor A [u] [i] ≤ 2*(per A:Int) := by omega
    have he := support_entry hm hk hn budget nn width floor supp u i
    apply Int.le_of_mul_le_mul_left _ (show 0 < (k:Int) by omega)
    calc
      _ = (k:Int)*minor A [u] [i]*((per A:Int)*A u i) := by ac_rfl
      _ ≤ 2*(per A:Int)*((per A:Int)*A u i) :=
          Int.mul_le_mul_of_nonneg_right cap
            (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _))
      _ = 2*((per A:Int)*per A*A u i) := by ac_rfl
      _ ≤ _ := Int.mul_le_mul_of_nonneg_left he (show (0:Int) ≤ 2 by decide)
      _ = _ := by
        rw [show (400:Int)=4*100 by decide,show (1000:Int)=10*100 by decide,
          show (100:Int) = 10*10 by decide,show (8:Int)=2*4 by decide]
        ac_rfl
  · rw [show A u i = 0 by omega,Int.natCast_zero,Int.mul_zero,Int.mul_zero]
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)
end Minc
