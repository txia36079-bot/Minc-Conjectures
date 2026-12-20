import PathDiagonal
import PathMixed
import PathCost

set_option exponentiation.threshold 1000
namespace Minc.Path
open Grid Kernel

structure Stage {n : Nat} (A B : Matrix n) (U V : List (Fin n))
    (k q ℓ W N t : Nat) (e r T L c : Int) : Prop where
  cond : Conditions A U V k q ℓ W e r L
  table : B = meanPath A U V N t
  denom : c = (N:Int)*U.length
  drift : Drift A B U V e r T c
  time : t ≤ N
  mesh : 0 < N
  precision : 1000 ≤ T
  width : 10^500 ≤ W

variable {n k q ℓ W N t : Nat} {A B : Matrix n} {U V : List (Fin n)}
    {e r T L c : Int} {a b i j u v : Fin n}

namespace Stage
variable (s : Stage A B U V k q ℓ W N t e r T L c)
include s

theorem pc : 0 < c := by
  rw [s.denom]
  exact Int.mul_pos (by have := s.mesh; omega)
    (by have := s.cond.groups.left_size; have := s.cond.size; omega)

theorem pb : 0 < (per B:Int) := by
  have h := (s.cond.box_mass s.drift s.precision s.pc).1
  have p := Int.mul_pos (Int.ofNat_pos.mpr s.cond.hp) (Int.pow_pos (m := n) s.pc)
  omega

theorem pr (i j : Fin n) : 0 < radius U V e r i j := by
  unfold radius
  split
  · exact s.cond.positive
  · exact s.cond.pr

theorem diag (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b) :
    (per B:Int) ≤ 2*H B a b (row B a) (row B a) ∧
      H B a b (row B a) (row B a) ≤ 2*(per B:Int) := by
  have d := s.drift
  rw [s.table,s.denom] at d
  rw [s.table]
  exact s.cond.diagonal d s.precision s.time s.mesh (Nat.le_trans (by decide) s.width) ha hb ab

theorem pair (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (hi : i ∈ U++V) (hj : j ∈ U++V) (hu : u ∈ U++V) (hv : v ∈ U++V) :
    bounded (10^71*(per B:Int)*radius U V e r i j*radius U V e r u v)
      ((c*per A)*(c*per A)*H B a b (dir A i j) (dir A u v)) := by
  have h := s.diag ha hb ab
  have pos : 0 < H B a b (row B a) (row B a) := by have := s.pb; omega
  have lin (x y) (hx : x ∈ U++V) (hy : y ∈ U++V) :
      bounded (10^35*(per B:Int)*radius U V e r x y)
        (c*per A*H B a b (row B a) (dir A x y)) := by
    rw [flip_H B a b,h_gradient B b a ab.symm]
    exact s.cond.grad_bound s.drift s.precision s.pc hb hx hy
  have len := two_length a b ab
  rw [double_erase] at len
  rw [show (10:Int)^71 = 10*10^35*10^35 by decide]
  exact mixed (background B a b) (row B a) (dir A i j) (dir A u v) (per B)
    (c*per A) _ _ _ (10^35) s.pb (Int.mul_pos s.pc (Int.ofNat_pos.mpr s.cond.hp))
    pos (s.pr i j) (s.pr u v) (by decide) rfl h.1 h.2 (lin i j hi hj) (lin u v hu hv)
    (s.cond.form_bound s.drift s.precision s.pc ha hb ab hi hj)
    (s.cond.form_bound s.drift s.precision s.pc ha hb ab hu hv)
    (fun z => Int.sub_nonneg_of_le (Hessian.reverse B (rest a b) _ (range_nd n) len _ z pos))
end Stage
end Minc.Path
