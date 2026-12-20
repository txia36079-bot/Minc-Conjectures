import TriAlgebra

namespace Minc.Cubic
variable {V : Type} [Add V] [Sub V] (F : Form V)

private theorem odd_cube (v z : V) :
    cube F (v+z) - cube F (v-z) = 6*F.L v v z + 2*cube F z := by
  simp only [cube,F.add,F.sub,add₂,sub₂,add₃,sub₃]
  have := F.rot v v z
  have := F.rot z v v
  omega

theorem polar_bound (x y z : V) (B : Int)
    (hpp : bounded B (cube F (x+y+z))) (hpm : bounded B (cube F (x+y-z)))
    (hmp : bounded B (cube F (x-y+z))) (hmm : bounded B (cube F (x-y-z))) :
    bounded B (6*F.L x y z) := by
  have plus := odd_cube F (x+y) z
  have minus := odd_cube F (x-y) z
  simp only [F.add,F.sub,add₂,sub₂,F.flip y x] at plus minus
  unfold bounded at *
  omega
end Minc.Cubic

namespace Minc.Stable
open Cubic

theorem tri_polar_bound {n : Nat} (A : Matrix n) (rs cs : List (Fin n)) (hc : cs.Nodup)
    (x y z : Fin n → Int) (B : Int)
    (hpp : bounded B (tri A rs cs (x+y+z) (x+y+z) (x+y+z)))
    (hpm : bounded B (tri A rs cs (x+y-z) (x+y-z) (x+y-z)))
    (hmp : bounded B (tri A rs cs (x-y+z) (x-y+z) (x-y+z)))
    (hmm : bounded B (tri A rs cs (x-y-z) (x-y-z) (x-y-z))) :
    bounded B (6*tri A rs cs x y z) :=
  polar_bound (tri_as_form A rs cs hc) x y z B hpp hpm hmp hmm
end Minc.Stable
