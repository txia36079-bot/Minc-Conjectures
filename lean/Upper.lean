import Gaussian
import Model
namespace Minc.Stable
variable {n : Nat}
def Upper (cs : List (Fin n)) (z : Fin n → GI) := ∀ i ∈ cs, 0 < (z i).im
def StableOn (A : Matrix n) (rs cs : List (Fin n)) :=
  ∀ z, Upper cs z → poly A z rs cs = 0 → ∀ w, poly A w rs cs = 0

def shifted (z : Fin n → GI) (j : Fin n) (F D : GI) (i : Fin n) :=
  GI.real D.norm * z i - if i = j then F*D.conj else 0

theorem shifted_upper (cs : List (Fin n)) (z : Fin n → GI) (j : Fin n) (F D : GI)
    (hz : Upper cs z) (hd : 0 < D.norm) (h : GI.cross F D < D.norm*(z j).im) :
    Upper cs (shifted z j F D) := by
  intro i hi
  have hpos := Int.mul_pos hd (hz i hi)
  unfold shifted
  by_cases e : i = j
  · subst i
    rw [if_pos rfl]
    change 0 < D.norm*(z j).im + 0*(z j).re - GI.cross F D
    rw [Int.zero_mul]; omega
  · rw [if_neg e]
    change 0 < D.norm*(z i).im + 0*(z i).re - 0
    rw [Int.zero_mul]; omega
end Minc.Stable
