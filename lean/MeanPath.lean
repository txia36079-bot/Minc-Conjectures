import GroupRows

namespace Minc
variable {n : Nat} (A : Matrix n) (U V : List (Fin n))

def meanDelta (i j : Fin n) : Int :=
  ((U.map fun a => A a j).sum : Int) - (U.length : Int)*A i j

def meanPath (N t : Nat) : Matrix n := fun i j =>
  if i ∈ U then (N-t)*U.length*A i j + t*(U.map fun a => A a j).sum
  else if i ∈ V then (N-t)*V.length*A i j + t*(V.map fun a => A a j).sum
  else N*U.length*A i j

theorem meanDelta_sum (j : Fin n) :
    (U.map fun i => meanDelta A U i j).sum = 0 := by
  have aux (l : List (Fin n)) (b d : Int) :
      (l.map fun i => b - d*A i j).sum =
      (l.length : Int)*b - d*((l.map fun i => A i j).sum : Int) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons,ih,Int.natCast_add,
        Int.natCast_one,Int.add_mul,Int.one_mul,Int.mul_add]
      omega
  unfold meanDelta
  rw [aux, Int.sub_self]

variable {U V} (N t : Nat) {i j : Fin n}

theorem meanPath_outside (hu : i ∉ U) (hv : i ∉ V) :
    meanPath A U V N t i j = N*U.length*A i j := by simp [meanPath,hu,hv]

theorem meanPath_start (size : U.length = V.length) (i j : Fin n) :
    meanPath A U V N 0 i j = N*U.length*A i j := by simp [meanPath,size]

variable (nd : (U ++ V).Nodup) {W : List (Fin n)} (side : W = U ∨ W = V)
include nd side

theorem meanPath_inside (hi : i ∈ W) :
    meanPath A U V N t i j = (N-t)*W.length*A i j + t*(W.map fun a => A a j).sum := by
  rcases side with rfl | rfl
  · simp [meanPath,hi]
  · have hu : i ∉ U := fun h => (List.pairwise_append.mp nd).2.2 i h i hi rfl
    simp [meanPath,hu,hi]

theorem meanPath_end (hi : i ∈ W) :
    meanPath A U V N N i j = N*(W.map fun a => A a j).sum := by
  rw [meanPath_inside A N N nd side hi]
  simp

theorem meanPath_step (ht : t < N) (hi : i ∈ W) :
    (meanPath A U V N (t+1) i j : Int) - meanPath A U V N t i j = meanDelta A W i j := by
  rw [meanPath_inside A N (t+1) nd side hi, meanPath_inside A N t nd side hi,
    show N-t = N-(t+1)+1 by omega]
  simp only [meanDelta,Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.add_mul,Int.one_mul]
  omega

theorem meanPath_diff {a : Fin n} (hi : i ∈ W) (ha : a ∈ W) :
    (meanPath A U V N t i j : Int) - meanPath A U V N t a j =
      ((N-t : Nat) : Int)*W.length*((A i j : Int)-A a j) := by
  rw [meanPath_inside A N t nd side hi, meanPath_inside A N t nd side ha]
  simp only [Int.natCast_add,Int.natCast_mul,Int.mul_sub]
  omega

end Minc
