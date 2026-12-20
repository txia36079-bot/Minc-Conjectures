import CutMass
import BandBalance

namespace Minc
open Cut
variable {n k q m : Nat} {A : Matrix n}

/-- A nontrivial cut satisfying the minor comparison needs at least
k/(2m) rows in the band when entries are bounded by m. -/
theorem band_size (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (cap : ∀ v j, A v j ≤ m) (p b : Fin n → Bool) (L : Nat) (hL : 0 < L)
    (hs : (List.finRange n).filter p ≠ [])
    (ht : (List.finRange n).filter (fun x => !p x) ≠ [])
    (h : ∀ v ∈ (List.finRange n).filter p,
      ∀ w ∈ (List.finRange n).filter (fun x => !p x), ∀ j,
      0 < A v j → 0 < A w j →
        k*minor A [w] [j] + L ≤ k*minor A [v] [j] + (if b v && b w then 2*L else 0)) :
    k ≤ 2*m*((List.finRange n).filter b).length := by
  let C := List.finRange n
  let S := C.filter p
  let T := C.filter (fun x => !p x)
  have part : (S ++ T).Perm C := List.filter_append_perm p C
  have len := (part.filter b).length_eq
  rw [List.filter_append,List.length_append] at len
  have pos := crossMass_pos hm hk (by omega) part hs ht
  have lo : crossMass A S T ≤ 2*crossMass A (S.filter b) (T.filter b) :=
    band_balance A hm.1 p b L hL h
  have hi := crossMass_bound hm.1 part cap b
  rw [len] at hi
  apply Nat.le_of_mul_le_mul_right _ pos
  apply Nat.le_trans (Nat.mul_le_mul_left k lo)
  rw [Nat.mul_left_comm k 2,Nat.mul_assoc 2 m, Nat.mul_assoc 2]
  exact Nat.mul_le_mul_left 2 hi

end Minc
