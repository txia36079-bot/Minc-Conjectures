import StageRows
import TriMixed

namespace Minc.Path.Stage
open Kernel Grid Stable

private theorem raise {a b x : Int} (le : a ≤ b) (h : bounded a x) : bounded b x := by
  unfold bounded at *; omega

variable {n k q ℓ W N t : Nat} {A B : Matrix n} {U V : List (Fin n)}
    {e r T L c : Int} {a b j : Fin n}
variable (s : Stage A B U V k q ℓ W N t e r T L c)
include s

theorem tri_indexed (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (hj : j ∈ U++V) (ja : j ≠ a) (jb : j ≠ b)
    (u v : Fin 3 → Fin n) (hu : ∀ i, u i ∈ U++V) (hv : ∀ i, v i ∈ U++V) :
    let R := fun i => radius U V e r (u i) (v i)
    let d := fun i => dir A (u i) (v i)
    bounded (10^240*(per B:Int)*R 0*R 1*R 2)
      ((c*per A)^3*tri B ((rest a b).erase j) (List.finRange n) (d 0) (d 1) (d 2)) := by
  intro R d
  have mem : j ∈ rest a b := rest_mem ja jb
  have nd : (rest a b).Nodup := (range_nd n).filter _
  have len := two_length a b ab
  rw [show ((List.finRange n).erase a).erase b = rest a b from double_erase a b] at len
  have size : (List.finRange n).length = ((rest a b).erase j).length + 3 := by
    rw [List.length_erase_of_mem mem]
    have := List.length_pos_of_mem mem
    omega
  have ident (x y) :
      tri B ((rest a b).erase j) (List.finRange n) (row B j) x y = H B a b x y := by
    unfold row
    rw [tri_contract B _ _ j x y (range_nd n),Hessian.front B _ _ j mem (range_nd n)]
    rfl
  have pr (i) : 0 < R i := s.pr _ _
  have pn := Int.le_of_lt s.pb
  have p (i) := Int.le_of_lt (pr i)
  have base := s.row_pair ha hb ab hj hj
  have z := tri_mixed B _ _ (range_nd n) size j nd.not_mem_erase
    (row B j) (fun _ => Int.ofNat_nonneg _) (per B) (c*per A) (10^73)
    d R s.pb (Int.mul_pos s.pc (Int.ofNat_pos.mpr s.cond.hp)) (by decide) pr
    (by rw [ident]; exact base.1) (by rw [ident]; exact base.2)
    (fun i => by rw [ident]; exact s.row_test ha hb ab hj (hu i) (hv i))
    (fun i l => by
      rw [ident]
      exact raise (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_right (by decide +kernel) pn) (p i)) (p l))
        (s.pair ha hb ab (hu i) (hv i) (hu l) (hv l)))
  exact raise (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right (by decide +kernel) pn)
      (p 0)) (p 1)) (p 2)) z

private def triple (x y z : Fin n) (i : Fin 3) := if i=0 then x else if i=1 then y else z

theorem tri_bound {i₁ j₁ i₂ j₂ i₃ j₃ : Fin n}
    (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (hj : j ∈ U++V) (ja : j ≠ a) (jb : j ≠ b)
    (h₁ : i₁ ∈ U++V) (g₁ : j₁ ∈ U++V) (h₂ : i₂ ∈ U++V) (g₂ : j₂ ∈ U++V)
    (h₃ : i₃ ∈ U++V) (g₃ : j₃ ∈ U++V) :
    bounded (10^240*(per B:Int)*radius U V e r i₁ j₁*radius U V e r i₂ j₂*radius U V e r i₃ j₃)
      ((c*per A)^3*tri B ((rest a b).erase j) (List.finRange n)
        (dir A i₁ j₁) (dir A i₂ j₂) (dir A i₃ j₃)) := by
  exact s.tri_indexed ha hb ab hj ja jb (triple i₁ i₂ i₃) (triple j₁ j₂ j₃)
    (by intro i; unfold triple; split <;> first | assumption | split <;> assumption)
    (by intro i; unfold triple; split <;> first | assumption | split <;> assumption)

end Minc.Path.Stage
