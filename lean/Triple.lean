import Exchange
namespace Minc
open Laplace
variable {n : Nat} (A : Matrix n) (u s t : Fin n)
def threeRows (x y z : Fin n → Nat) : Matrix n :=
  fun r => if r=u then x else if r=s then y else if r=t then z else A r
def triple (x y z : Fin n → Nat) := per (threeRows A u s t x y z)

theorem per_add_row (B C : Matrix n) (other : ∀ r, r ≠ u → A r = B r ∧ A r = C r)
    (h : ∀ i, A u i = B u i + C u i) : per A = per B + per C := by
  have b (i) : minor A [u] [i] = minor B [u] [i] := by
    rw [first_erase,first_erase]
    exact Update.same _ _ (fun r hr => (other r (by intro e; subst r; exact (range_nd n).not_mem_erase hr)).1)
  have c (i) : minor A [u] [i] = minor C [u] [i] := by
    rw [first_erase,first_erase]
    exact Update.same _ _ (fun r hr => (other r (by intro e; subst r; exact (range_nd n).not_mem_erase hr)).2)
  rw [laplace_row A u,laplace_row B u,laplace_row C u]
  simp only [h,← b,← c,Nat.add_mul]
  exact Laplace.add _ _ _

theorem per_interchange (B : Matrix n) (hus : u ≠ s) (h : A u = B s)
    (g : A s = B u) (o : ∀ r, r ≠ u → r ≠ s → A r = B r) : per A = per B := by
  have d := range_nd n
  unfold per
  rw [expand_row A _ _ u (member u) d, expand_row B _ _ s (member s) d]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [h,expand_row A _ _ s ((List.mem_erase_of_ne hus.symm).mpr (member s)) (d.erase i),
    expand_row B _ _ u ((List.mem_erase_of_ne hus).mpr (member u)) (d.erase i),g,List.erase_comm s u]
  congr 2
  apply List.map_congr_left
  intro j _
  congr 1
  apply Update.same
  intro r hr
  exact o r (by intro e; subst r; exact d.not_mem_erase (List.mem_of_mem_erase hr))
    (by intro e; subst r; exact (d.erase u).not_mem_erase hr)

variable (hus : u ≠ s) (hut : u ≠ t) (hst : s ≠ t)
include hus hut hst
set_option linter.unusedSectionVars false
theorem triple_add1 (x y z w : Fin n → Nat) :
    triple A u s t (fun i => x i + y i) z w =
    triple A u s t x z w + triple A u s t y z w := by
  apply per_add_row _ u
  · intro r h; simp [threeRows,h]
  · intro i; simp [threeRows,hus.symm,hut.symm,hst.symm]

theorem triple_add2 (x y z w : Fin n → Nat) :
    triple A u s t x (fun i => y i + z i) w =
    triple A u s t x y w + triple A u s t x z w := by
  apply per_add_row _ s
  · intro r h; simp [threeRows,h]
  · intro i; simp [threeRows,hus.symm,hut.symm,hst.symm]

theorem triple_add3 (x y z w : Fin n → Nat) :
    triple A u s t x y (fun i => z i + w i) =
    triple A u s t x y z + triple A u s t x y w := by
  apply per_add_row _ t
  · intro r h; simp [threeRows,h]
  · intro i; simp [threeRows,hus.symm,hut.symm,hst.symm]

theorem triple_swap12 (x y z : Fin n → Nat) :
    triple A u s t x y z = triple A u s t y x z := by
  apply per_interchange _ u s _ hus
  · simp [threeRows,hus.symm]
  · simp [threeRows,hus.symm]
  · intro r hu hs; simp [threeRows,hu,hs]

theorem triple_swap23 (x y z : Fin n → Nat) :
    triple A u s t x y z = triple A u s t x z y := by
  apply per_interchange _ s t _ hst
  · simp [threeRows,hus.symm,hut.symm,hst.symm]
  · simp [threeRows,hus.symm,hut.symm,hst.symm]
  · intro r hs ht; simp [threeRows,hs,ht]
end Minc
