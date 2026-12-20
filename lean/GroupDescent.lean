import GroupRows
import ExtremeDescent

namespace Minc

/-- The two-group descent estimate in integer units. R bounds the inverse
squared curvature ratio. D can be chosen after the target mass M. -/
def GroupDescentAt (W : Nat) : Prop :=
  ∀ R : Nat, 0 < R → ∃ M D : Nat, 10^6 ≤ M ∧ 1000 ≤ D ∧
    ∀ {n k q ℓ : Nat} {A : Matrix n} {X V : List (Fin n)} {u s : Fin n} {h r : Int},
    LocalMinimum A k q → 8 ≤ k → k ≤ n → q*3 ≤ k →
    GroupRows A X V ℓ h r → u ∈ X → s ∈ V →
    0 < ℓ → q*(2*ℓ) ≤ k → D*ℓ ≤ k →
    0 < h → (D:Int)*h ≤ r → (W:Int)*r ≤ (per A:Int) →
    (M:Int)*per A*per A ≤ (ℓ:Int)*r*r →
    (ℓ:Int)*r*r ≤ (400000:Int)*M*per A*per A →
    r*r ≤ (R:Int)*gapNum A u s →
    ImprovesMean A k (X ++ V)

abbrev GroupDescent := GroupDescentAt 1000

theorem GroupRows.budget {n k q ℓ : Nat} {A : Matrix n}
    {X V : List (Fin n)} {h r : Int} (g : GroupRows A X V ℓ h r)
    (pos : 0 < ℓ) (cost : q*(2*ℓ) ≤ k) :
    (X++V).Nodup ∧ 0 < (X++V).length ∧ q*(X++V).length ≤ k := by
  rw [List.length_append,g.left_size,g.right_size,← Nat.two_mul]
  exact ⟨g.distinct,by omega,cost⟩

end Minc
