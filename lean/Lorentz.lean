import Signature
import Leading
namespace Minc.Hessian
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

/-- Reverse Cauchy for the two free columns, allowing arbitrary zeros. -/
theorem reverse (hc : cs.Nodup) (hlen : cs.length = rs.length + 2)
    (b x : Fin n → Int) (hb : 0 < form A rs cs b b) :
    form A rs cs b b * form A rs cs x x ≤ form A rs cs b x * form A rs cs b x := by
  apply cauchy_of_bump A rs cs b x hb
  intro N _ hn
  exact OneDirection.reverse _ _ _ (one_positive (bump A N) rs cs hc hlen
    (fun i _ j _ => bump_positive A N i j)) b x hn

theorem orthogonal (hc : cs.Nodup) (hlen : cs.length = rs.length + 2)
    (b x : Fin n → Int) (hb : 0 < form A rs cs b b) (h : form A rs cs b x = 0) :
    form A rs cs x x ≤ 0 := by
  have v := reverse A rs cs hc hlen b x hb
  apply Int.le_of_mul_le_mul_left _ hb
  rw [h, Int.mul_zero] at v
  rw [Int.mul_zero]
  exact v
end Minc.Hessian
