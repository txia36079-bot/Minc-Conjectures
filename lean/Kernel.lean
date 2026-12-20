import Model
import Schur

/-!
The three-row minor kernel from Section 5. Entries are multiplied by P.
Evaluating the resulting Schur form on integral vectors involves no division.
-/
namespace Minc.Kernel
open Schur
variable {n : Nat} (A : Matrix n) (u s t i : Fin n)

/-- Delete three distinct columns, with repeated indices interpreted as zero. -/
def entry (j l : Fin n) : Int :=
  if i = j ∨ i = l ∨ j = l then 0
  else (minor A [u,s,t] [i,j,l] : Int)

theorem entry_symm (j l : Fin n) : entry A u s t i j l = entry A u s t i l j := by
  by_cases h : i = j ∨ i = l ∨ j = l
  · have h' : i = l ∨ i = j ∨ l = j := by rw [or_left_comm, show l = j ↔ j = l from eq_comm]; exact h
    simp [entry, h, h']
  have h' : ¬ (i = l ∨ i = j ∨ l = j) := by rw [or_left_comm, show l = j ↔ j = l from eq_comm]; exact h
  simp only [entry, h, h', if_false, minor]
  have e : (fun c : Fin n => ![i,j,l].contains c) = (fun c : Fin n => ![i,l,j].contains c) := by
    funext c
    simp [List.contains_cons, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]
  rw [e]

private def total {ι : Type} (xs : List ι) (f : ι → Int) := (xs.map f).sum

private theorem total_add {ι : Type} (xs : List ι) (f g : ι → Int) :
    total xs (fun j => f j + g j) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

private theorem total_lin {ι : Type} (xs : List ι) (f g : ι → Int) (c d : Int) :
    total xs (fun j => c * f j - d * g j) = c * total xs f - d * total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at *
    omega

private theorem transpose {ι : Type} (xs ys : List ι) (f : ι → ι → Int) :
    total xs (fun j => total ys (f j)) = total ys (fun l => total xs (fun j => f j l)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons a ys ih => simp [total] at *; exact ih
  | cons a xs ih =>
    change total ys (f a) + total xs (fun j => total ys (f j)) =
      total ys (fun l => f a l + total xs (fun j => f j l))
    rw [ih, total_add]

def bilinear (x y : Vec (Fin n)) : Int :=
  total (List.finRange n) fun j => total (List.finRange n) fun l =>
    x j * y l * entry A u s t i j l

theorem symm (x y : Vec (Fin n)) : bilinear A u s t i x y = bilinear A u s t i y x := by
  unfold bilinear
  rw [transpose _ _ (fun j l => x j * y l * entry A u s t i j l)]
  congr 1
  funext l
  congr 1
  funext j
  rw [Int.mul_comm (x j), entry_symm]

theorem lin (c d : Int) (x y z : Vec (Fin n)) :
    bilinear A u s t i (diff c d x y) z =
    c * bilinear A u s t i x z - d * bilinear A u s t i y z := by
  unfold bilinear
  simp only [diff, Int.sub_mul, Int.mul_assoc, total_lin]

def form : Form (Fin n) where
  K := bilinear A u s t i
  symm := symm A u s t i
  lin := lin A u s t i

def row (j : Fin n) : Int := A t j

def schur := M (form A u s t i) (row A t)

theorem kernel (x : Vec (Fin n)) : schur A u s t i x (row A t) = 0 :=
  Schur.kernel (form A u s t i) (row A t) x

theorem psd (hg : 0 < bilinear A u s t i (row A t) (row A t))
    (hn : ∀ y, bilinear A u s t i y (row A t) = 0 → bilinear A u s t i y y ≤ 0)
    (x : Vec (Fin n)) : 0 ≤ schur A u s t i x x :=
  Schur.psd (form A u s t i) (row A t) hg hn x
end Minc.Kernel
