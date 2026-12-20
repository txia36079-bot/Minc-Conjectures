import Std
namespace Minc
structure GI where
  re : Int
  im : Int
  deriving DecidableEq, Repr
namespace GI
instance : Zero GI := ⟨⟨0,0⟩⟩
instance : OfNat GI 1 := ⟨⟨1,0⟩⟩
instance : Add GI := ⟨fun a b => ⟨a.re+b.re,a.im+b.im⟩⟩
instance : Sub GI := ⟨fun a b => ⟨a.re-b.re,a.im-b.im⟩⟩
instance : Mul GI := ⟨fun a b => ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩⟩
def real (a : Int) : GI := ⟨a,0⟩
def conj (a : GI) : GI := ⟨a.re,-a.im⟩
def norm (a : GI) := a.re*a.re+a.im*a.im
def cross (a b : GI) := (a*b.conj).im
def sum {ι : Type} (l : List ι) (f : ι → GI) := l.foldr (fun i s => f i + s) 0
theorem ext {x y : GI} (h : x.re = y.re) (g : x.im = y.im) : x = y := by
  cases x; cases y; simp_all
end GI
namespace Stable
variable {n : Nat}
def poly (A : Fin n → Fin n → Nat) (z : Fin n → GI) : List (Fin n) → List (Fin n) → GI
  | [], cs => cs.foldr (fun j p => z j * p) 1
  | r::rs, cs => GI.sum cs (fun j => GI.real (A r j) * poly A z rs (cs.erase j))
end Stable
end Minc
