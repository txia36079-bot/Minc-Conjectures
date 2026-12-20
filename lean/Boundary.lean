import Stability
import Leading

/-!
Closed upper-half-plane sign via the integer perturbation N z + i.
The real and imaginary coordinates are tracked separately and only the
leading coefficient of the cross product is used in the limit.
-/
namespace Minc.Stable
open Hessian
variable {n : Nat}

def GLeading (d : Nat) (f : Nat → GI) (a : GI) : Prop :=
  Leading d (fun N => (f N).re) a.re ∧ Leading d (fun N => (f N).im) a.im

namespace GLeading
variable {d e : Nat} {f g : Nat → GI} {a b : GI}

theorem const (x : GI) : GLeading 0 (fun _ => x) x :=
  ⟨Leading.const _,Leading.const _⟩

theorem add (hf : GLeading d f a) (hg : GLeading d g b) :
    GLeading d (fun N => f N + g N) (a + b) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem mul (hf : GLeading d f a) (hg : GLeading e g b) :
    GLeading (d+e) (fun N => f N * g N) (a * b) :=
  ⟨(hf.1.mul hg.1).sub (hf.2.mul hg.2),(hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem sum (l : List (Fin n)) (F : Fin n → Nat → GI) (A : Fin n → GI)
    (h : ∀ i ∈ l, GLeading d (F i) (A i)) :
    GLeading d (fun N => GI.sum l (fun i => F i N)) (GI.sum l A) := by
  induction l with
  | nil =>
    have hz : Leading d (fun _ => 0) 0 := ⟨0, by decide, by simp [mag]⟩
    exact ⟨hz,hz⟩
  | cons i l ih => exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem cross (hf : GLeading d f a) (hg : GLeading e g b) :
    Leading (d+e) (fun N => GI.cross (f N) (g N)) (GI.cross a b) := by
  have ident (x y : GI) : GI.cross x y = x.im * y.re - x.re * y.im := by
    change x.re * (-y.im) + x.im * y.re = _
    rw [Int.mul_neg]
    omega
  simp only [ident]
  exact (hf.2.mul hg.1).sub (hf.1.mul hg.2)

end GLeading

def liftUpper (z : Fin n → GI) (N : Nat) (j : Fin n) : GI :=
  ⟨(N : Int) * (z j).re,(N : Int) * (z j).im + 1⟩

theorem lift_leading (z : Fin n → GI) (j : Fin n) :
    GLeading 1 (fun N => liftUpper z N j) (z j) := by
  have aux (a b : Int) : Leading 1 (fun N => (N : Int) * a + b) a := by
    refine ⟨mag b,mag_nn _,?_⟩
    intro N _
    rw [Int.pow_succ,Int.pow_zero,Int.one_mul,
      show (N : Int)*a + b - (N : Int)*a = b by omega]
    exact Int.le_refl _
  exact ⟨by simpa only [Int.add_zero] using aux (z j).re 0, aux (z j).im 1⟩

theorem poly_leading (A : Matrix n) (rs cs : List (Fin n)) (z : Fin n → GI)
    (len : rs.length ≤ cs.length) :
    GLeading (cs.length-rs.length) (fun N => poly A (liftUpper z N) rs cs)
      (poly A z rs cs) := by
  induction rs generalizing cs with
  | nil =>
    simp only [List.length_nil,Nat.sub_zero]
    induction cs with
    | nil => exact GLeading.const 1
    | cons j cs ih =>
      rw [List.length_cons,Nat.add_comm]
      exact (lift_leading z j).mul (ih (Nat.zero_le _))
  | cons r rs ih =>
    simp only [poly]
    apply GLeading.sum
    intro j hj
    have e := List.length_erase_of_mem hj
    rw [List.length_cons] at len
    have p := (GLeading.const (GI.real (A r j))).mul
      (ih (cs.erase j) (by omega))
    rw [Nat.zero_add,e,show cs.length-1-rs.length = cs.length-(r::rs).length by
      rw [List.length_cons]; omega] at p
    exact p

theorem boundary_nonpos (A : Matrix n) (rs cs : List (Fin n))
    (hc : cs.Nodup) (hl : rs.length < cs.length)
    (z : Fin n → GI) (hz : ∀ j ∈ cs, 0 ≤ (z j).im) (r : Fin n) :
    GI.cross (poly A z (r::rs) cs) (poly A z rs cs) ≤ 0 := by
  have h := (poly_leading A (r::rs) cs z hl).cross (poly_leading A rs cs z (by omega))
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨K,hK⟩ := h.positive bad
  have hup : Upper cs (liftUpper z K) := by
    intro j hj
    have := Int.mul_nonneg (Int.ofNat_nonneg K) (hz j hj)
    change 0 < (K : Int) * (z j).im + 1
    omega
  have h1 := direction_nonpos A rs cs hc hl _ hup r
  have h2 := hK K (Nat.le_refl _)
  omega

end Minc.Stable
