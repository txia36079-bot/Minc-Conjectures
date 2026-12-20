import Std
namespace Minc.Graph
variable {n : Nat}
def sum (l : List (Fin n)) (f : Fin n → Int) := (l.map f).sum
def lap (l : List (Fin n)) (W : Fin n → Fin n → Int) (x : Fin n → Int) (i : Fin n) :=
  sum l fun j => W i j * (x i - x j)
end Minc.Graph
