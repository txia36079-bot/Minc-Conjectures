import Std
namespace Minc.Stable
def factorial : Nat → Nat
  | 0 => 1
  | m+1 => factorial m * (m+1)
end Minc.Stable
