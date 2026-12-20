import MeanPath
import GridTaylor

namespace Minc
open Grid
variable {n : Nat} (A : Matrix n) (U V : List (Fin n))

def pathDelta (i j : Fin n) : Int :=
  if i ∈ U then meanDelta A U i j else if i ∈ V then meanDelta A V i j else 0

theorem meanPath_linear (N t : Nat) (ht : t ≤ N) (i j : Fin n) :
    (meanPath A U V N t i j : Int) =
      N*(meanPath A U V 1 0 i j : Int) + t*pathDelta A U V i j := by
  have aux (W : List (Fin n)) :
      (((N-t)*W.length*A i j + t*(W.map fun a => A a j).sum : Nat) : Int) =
      N*((W.length*A i j : Nat) : Int) + t*meanDelta A W i j := by
    simp only [meanDelta, Int.natCast_add, Int.natCast_mul, Int.ofNat_sub ht,
      Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    omega
  by_cases hu : i ∈ U
  · simpa [meanPath,pathDelta,hu] using aux U
  by_cases hv : i ∈ V
  · simpa [meanPath,pathDelta,hu,hv] using aux V
  simp [meanPath,pathDelta,hu,hv,Int.mul_assoc]

theorem meanPath_taylor (i j : Fin n) :
    Taylor 1 (fun N t => (meanPath A U V N t i j : Int)) (fun _ _ => pathDelta A U V i j) := by
  obtain ⟨C,h⟩ := Taylor.linear (meanPath A U V 1 0 i j) (pathDelta A U V i j)
  refine ⟨C,?_⟩
  intro N t ht
  simp only [delta,meanPath_linear A U V N t (Nat.le_of_lt ht) i j,
    meanPath_linear A U V N (t+1) ht i j]
  exact h N t ht

end Minc
