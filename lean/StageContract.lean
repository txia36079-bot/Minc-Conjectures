import PathStage
import QuartMixed
import MoveFront
namespace Minc.Path
open Kernel Stable
variable {n : Nat} (B : Matrix n) (a b j l : Fin n)

abbrev third := tri B ((rest a b).erase j) (List.finRange n)
abbrev fourth := quart B (((rest a b).erase j).erase l) (List.finRange n)

theorem third_contract (ja : j ≠ a) (jb : j ≠ b) (x y : Fin n → Int) :
    third B a b j (row B j) x y = H B a b x y := by
  unfold third row
  rw [tri_contract B _ _ j x y (range_nd n),
    Hessian.front B _ _ j (rest_mem ja jb) (range_nd n)]
  rfl

theorem fourth_contract (la : l ≠ a) (lb : l ≠ b) (lj : l ≠ j) (x y z : Fin n → Int) :
    fourth B a b j l (row B l) x y z = third B a b j x y z := by
  have hl := (List.mem_erase_of_ne lj).mpr (rest_mem la lb)
  unfold fourth third row
  rw [quart_contract B _ _ l x y z (range_nd n),tri_form,tri_form]
  congr 2
  funext i
  rw [Hessian.front B _ _ l hl ((range_nd n).erase i)]

theorem four_fresh (ab : a ≠ b) (ja : j ≠ a) (jb : j ≠ b)
    (la : l ≠ a) (lb : l ≠ b) (lj : l ≠ j) :
    let rs := ((rest a b).erase j).erase l
    (List.finRange n).length = rs.length + 4 ∧ l ∉ rs ∧ j ∉ l::rs := by
  intro rs
  have hj := rest_mem ja jb
  have hl := (List.mem_erase_of_ne lj).mpr (rest_mem la lb)
  have nd : (rest a b).Nodup := (range_nd n).filter _
  refine ⟨?_, (nd.erase j).not_mem_erase, ?_⟩
  · unfold rs
    rw [List.length_erase_of_mem hl,List.length_erase_of_mem hj]
    have h := two_length a b ab
    rw [show ((List.finRange n).erase a).erase b = rest a b from double_erase a b] at h
    have l1 := List.length_pos_of_mem hl
    rw [List.length_erase_of_mem hj] at l1
    omega
  · intro mem
    rcases List.mem_cons.mp mem with eq|m
    · exact lj eq.symm
    exact nd.not_mem_erase (List.mem_of_mem_erase m)
end Minc.Path
