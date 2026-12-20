import FirstVariation
import GridPath
import GridSum
import GridMul
import GridControl

namespace Minc
open Grid
variable {n : Nat} (A : Matrix n) (U V : List (Fin n))

private theorem cast_products (cs : List (Fin n)) (f g : Fin n → Nat) :
    ((cs.map fun j => f j * g j).sum:Int) = (cs.map fun j => (f j:Int) * g j).sum := by
  induction cs with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_mul,ih]

theorem meanPath_expansion (rs cs : List (Fin n)) (hr : rs.Nodup) (hc : cs.Nodup) :
    Taylor rs.length (fun N t => (expand (meanPath A U V N t) rs cs:Int))
      (fun N t => variation (meanPath A U V N t) (pathDelta A U V) rs cs) := by
  induction rs generalizing cs with
  | nil =>
    exact Taylor.const ((if cs.isEmpty then 1 else 0 : Nat):Int)
  | cons r rs ih =>
    let B := meanPath A U V
    let D := pathDelta A U V
    have eq (N t : Nat) :
        (expand (B N t) (r::rs) cs:Int) =
        (cs.map fun j => (B N t r j:Int)*expand (B N t) rs (cs.erase j)).sum :=
      cast_products cs (B N t r) (fun j => expand (B N t) rs (cs.erase j))
    change Taylor (r::rs).length (fun N t => (expand (B N t) (r::rs) cs:Int))
      (fun N t => variation (B N t) D (r::rs) cs)
    simp only [eq,variation_cons _ _ _ _ _ hr hc,List.length_cons,Nat.add_comm rs.length]
    exact Taylor.sum cs
      (fun j N t => (B N t r j:Int)*expand (B N t) rs (cs.erase j))
      (fun j N t => D r j*(expand (B N t) rs (cs.erase j):Int) +
        (B N t r j:Int)*variation (B N t) D rs (cs.erase j))
      (fun j _ => (meanPath_taylor A U V r j).mul
        (ih _ (List.nodup_cons.mp hr).2 (hc.erase j)))

theorem meanPath_per :
    Taylor n (fun N t => (per (meanPath A U V N t):Int))
      (fun N t => variation (meanPath A U V N t) (pathDelta A U V)
        (List.finRange n) (List.finRange n)) := by
  simpa only [List.length_finRange,per] using
    meanPath_expansion A U V _ _ (range_nd n) (range_nd n)
end Minc
