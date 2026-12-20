import EnergyUpper
import FormSum
import RowCoordinates

namespace Minc.Raw
open Average Kernel
variable {n : Nat} (A : Matrix n) (u s : Fin n)

def dot (x y : Fin n → Int) := total (List.finRange n) (fun j => x j*y j)
def image (x : Fin n → Int) (t : Fin n) := dot (row A t) x
def gram (x : Fin n → Int) (j : Fin n) :=
  total (List.finRange n) (fun t => image A x t*row A t j)
def col (i j : Fin n) :=
  total (List.finRange n) (fun t => row A t i*row A t j)
def M := Schur.M (background A u s) (row A s)

def residual (k : Nat) (i : Fin n) (y : Fin n → Int) :=
  (k:Int)^2*M A u s (unitZ i) y - M A u s (col A i) y - (per A:Int)^2*y i

def error (k : Nat) (x y : Fin n → Int) :=
  dot x (fun i => residual A u s k i y)
end Minc.Raw
