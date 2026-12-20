import CubicEval
namespace Minc.Stable
def quarticGI (a b c d e : Int) (X Y : GI) : GI :=
  X*cubicGI a b c d X Y + Y*cubicGI b c d e X Y
end Minc.Stable
