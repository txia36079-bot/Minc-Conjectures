import PolarFour
import QuartContract
import BackgroundEntries
import TriAlgebra
import MoveFront

namespace Minc.Kernel
open Stable
variable {n : Nat} (A : Matrix n) (a b s j : Fin n)

private theorem shift_sum (l : List (Fin n)) (f g : Fin n → Int) :
    (l.map fun i => f i - g i).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem gradient_shift (hsj : s ≠ j) (d : Fin n → Int) :
    ((List.finRange n).map fun i => d i * ((minor A [s] [i]:Int)-minor A [j] [i])).sum =
      H A s j (Schur.diff 1 1 (row A j) (row A s)) d := by
  let v := Schur.diff 1 1 (row A j) (row A s)
  have unit (i) : H A s j (unitZ i) v = (minor A [s] [i]:Int)-minor A [j] [i] := by
    let B := background A s j
    rw [← background_is A s j i hsj,← background_iu A s j i hsj]
    change B.K (unitZ i) v = B.K (unitZ i) (row A j) - B.K (unitZ i) (row A s)
    rw [B.symm, B.symm (unitZ i) (row A j), B.symm (unitZ i) (row A s)]
    simpa only [Int.one_mul] using B.lin 1 1 (row A j) (row A s) (unitZ i)
  rw [show H A s j v d = H A s j d v from Hessian.form_symm A _ _ _ _,h_entries]
  congr 2
  funext i
  rw [← unit,h_unit]
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [Int.mul_assoc] at ih
    simp only [List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc,second_symm A s j k i,ih]

theorem hessian_shift (hsb : s ≠ b) (hjb : j ≠ b) (hsj : s ≠ j) (d x : Fin n → Int) :
    H A b s d x - H A b j d x =
    tri A ((rest b s).erase j) (List.finRange n) (Schur.diff 1 1 (row A j) (row A s)) d x := by
  have eq : (rest b s).erase j = (rest b j).erase s := by
    rw [← show ((List.finRange n).erase b).erase s = rest b s from double_erase b s,
      ← show ((List.finRange n).erase b).erase j = rest b j from double_erase b j,List.erase_comm s j]
  rw [show Schur.diff 1 1 (row A j) (row A s) = (fun i => row A j i - row A s i) by funext i; simp [Schur.diff],tri_sub]
  rw [show row A j = (fun i => (A j i:Int)) from rfl,
      show row A s = (fun i => (A s i:Int)) from rfl,
      tri_contract A _ _ j d x (range_nd n),Hessian.front A _ _ j (rest_mem hjb hsj.symm) (range_nd n),
      eq,tri_contract A _ _ s d x (range_nd n),Hessian.front A _ _ s (rest_mem hsb hsj) (range_nd n)]
  rfl

private theorem shift_contract (rs : List (Fin n)) (hj : j ∈ rs) (d x y : Fin n → Int) :
    quart A (rs.erase j) (List.finRange n) (row A j) d x y =
      tri A rs (List.finRange n) d x y := by
  rw [show row A j = (fun i => (A j i:Int)) from rfl,quart_contract A _ _ j d x y (range_nd n),
    tri_form,tri_form]
  congr 2
  funext i
  rw [Hessian.front A _ _ j hj ((range_nd n).erase i)]

theorem tri_shift (hsa : s ≠ a) (hsb : s ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (hsj : s ≠ j) (d x y : Fin n → Int) :
    tri A ((rest a b).erase s) (List.finRange n) d x y -
      tri A ((rest a b).erase j) (List.finRange n) d x y =
    quart A (((rest a b).erase s).erase j) (List.finRange n)
      (Schur.diff 1 1 (row A j) (row A s)) d x y := by
  have hj := (List.mem_erase_of_ne hsj.symm).mpr (rest_mem hja hjb)
  have hs := (List.mem_erase_of_ne hsj).mpr (rest_mem hsa hsb)
  rw [← shift_contract A j _ hj d x y,← shift_contract A s _ hs d x y,List.erase_comm j s]
  simp only [quart,Schur.diff,Int.one_mul,Int.sub_mul,shift_sum]
end Minc.Kernel
