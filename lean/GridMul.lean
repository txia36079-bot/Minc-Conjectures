import GridTaylor

namespace Minc.Grid

private theorem triple_bound (a b c : Int) (r T : Nat)
    (ha : r*a.natAbs ≤ T) (hb : r*b.natAbs ≤ T) (hc : r*c.natAbs ≤ T) :
    r*(a+b+c).natAbs ≤ 3*T := by
  have h := Nat.mul_le_mul_left r (Int.natAbs_add_le (a+b) c)
  have g := Nat.mul_le_mul_left r (Int.natAbs_add_le a b)
  rw [Nat.mul_add] at h g
  omega

private theorem scaled_product (a b : Int) (r s X Y : Nat)
    (ha : r*a.natAbs ≤ X) (hb : s*b.natAbs ≤ Y) :
    r*s*(a*b).natAbs ≤ X*Y := by
  rw [Int.natAbs_mul,show r*s*(a.natAbs*b.natAbs) = r*a.natAbs*(s*b.natAbs) by ac_rfl]
  exact Nat.mul_le_mul ha hb

/-- The product rule survives uniform discretization. The product of
the two first differences belongs to the second order remainder. -/
theorem Taylor.mul {m l : Nat} {F G D E : Field} (f : Taylor m F D) (g : Taylor l G E) :
    Taylor (m+l) (fun N t => F N t * G N t)
      (fun N t => D N t * G N t + F N t * E N t) := by
  obtain ⟨A,hA⟩ := f
  obtain ⟨B,hB⟩ := g
  refine ⟨3*(A*B),?_⟩
  intro N t ht
  obtain ⟨f₀,f₁,f₂⟩ := hA N t ht
  obtain ⟨g₀,g₁,g₂⟩ := hB N t ht
  have f0 : 1*(F N t).natAbs ≤ A*N^m := by simpa using f₀
  have g0 : 1*(G N t).natAbs ≤ B*N^l := by simpa using g₀
  have both := scaled_product _ _ _ _ _ _ f₁ g₁
  have weak := Nat.le_trans (Nat.mul_le_mul_right (delta F N t * delta G N t).natAbs
    (show N ≤ N*N by
      have a := Nat.mul_le_mul_left N (show 1 ≤ N by omega)
      simpa using a)) both
  have d : delta (fun N t => F N t * G N t) N t =
      delta F N t * G N t + F N t * delta G N t + delta F N t * delta G N t := by
    simp only [delta,Int.sub_mul,Int.mul_sub]
    omega
  have e : delta (fun N t => F N t * G N t) N t -
      (D N t * G N t + F N t * E N t) =
      (delta F N t - D N t) * G N t + F N t * (delta G N t - E N t) +
      delta F N t * delta G N t := by
    rw [d,Int.sub_mul,Int.mul_sub]
    omega
  rw [Nat.pow_add,show 3*(A*B)*(N^m*N^l) = 3*(A*N^m*(B*N^l)) by ac_rfl,e,d]
  refine ⟨?_,?_,?_⟩
  · rw [Int.natAbs_mul]
    have := Nat.mul_le_mul f₀ g₀
    omega
  · apply triple_bound
    · simpa only [Nat.mul_one] using scaled_product _ _ _ _ _ _ f₁ g0
    · simpa only [Nat.one_mul] using scaled_product _ _ _ _ _ _ f0 g₁
    · exact weak
  · apply triple_bound
    · simpa only [Nat.mul_one] using scaled_product _ _ _ _ _ _ f₂ g0
    · simpa only [Nat.one_mul] using scaled_product _ _ _ _ _ _ f0 g₂
    · exact both

end Minc.Grid
