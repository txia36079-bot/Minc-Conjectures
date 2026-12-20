import GridTaylor

namespace Minc.Grid
variable {m : Nat} {F D G E : Field}

private theorem scaled_add (a b : Int) (n x y : Nat) (ha : n*a.natAbs ≤ x)
    (hb : n*b.natAbs ≤ y) : n*(a+b).natAbs ≤ x+y := by
  have h := Nat.mul_le_mul_left n (Int.natAbs_add_le a b)
  rw [Nat.mul_add] at h
  exact Nat.le_trans h (Nat.add_le_add ha hb)

theorem Taylor.add (f : Taylor m F D) (g : Taylor m G E) :
    Taylor m (fun N t => F N t + G N t) (fun N t => D N t + E N t) := by
  obtain ⟨a,fa⟩ := f
  obtain ⟨b,gb⟩ := g
  refine ⟨a+b,?_⟩
  intro N t ht
  obtain ⟨f₀,f₁,f₂⟩ := fa N t ht
  obtain ⟨g₀,g₁,g₂⟩ := gb N t ht
  have eq : delta (fun N t => F N t + G N t) N t = delta F N t + delta G N t := by
    simp only [delta]; omega
  rw [eq,Nat.add_mul,show delta F N t + delta G N t - (D N t + E N t) =
    (delta F N t-D N t)+(delta G N t-E N t) by omega]
  exact ⟨Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add f₀ g₀),
    scaled_add _ _ _ _ _ f₁ g₁,scaled_add _ _ _ _ _ f₂ g₂⟩

theorem Taylor.sum {ι : Type} (l : List ι) (F D : ι → Field)
    (h : ∀ i ∈ l, Taylor m (F i) (D i)) :
    Taylor m (fun N t => (l.map fun i => F i N t).sum)
      (fun N t => (l.map fun i => D i N t).sum) := by
  induction l with
  | nil => exact ⟨0,fun N t _ => by simp [delta]⟩
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end Minc.Grid
