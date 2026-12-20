import ExtremeLevel
import IntervalRows
import Close

namespace Minc
variable {n k q : Nat} {A : Matrix n} {u i : Fin n} {b r : Int}

/-- Select an integer precision for the short-crossing inequality. -/
private theorem endpoint_precision (P : Int) (hr : 0 < r) (width : 100*r ≤ P)
    (floor : 10^6*P^2 ≤ (k:Int)*r^2) :
    ∃ d : Nat, 2 ≤ d ∧ 2*d*d ≤ k ∧ 4*P ≤ (d:Int)*r := by
  have rem := Int.emod_add_ediv (4*P) r
  have lo := Int.emod_nonneg (4*P) (show r ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos (4*P) hr
  have dp : 2 ≤ 4*P/r+1 := by
    apply Int.le_of_mul_le_mul_left _ hr
    rw [Int.mul_add,Int.mul_one,Int.mul_comm r 2]
    omega
  let d := (4*P/r+1).toNat
  have de : (d:Int) = 4*P/r+1 := Int.toNat_of_nonneg (by omega)
  have dr : 4*P ≤ (d:Int)*r ∧ (d:Int)*r ≤ 5*P := by
    rw [de, Int.mul_comm _ r,Int.mul_add,Int.mul_one]
    omega
  refine ⟨d,by omega,?_,dr.1⟩
  have sq := Int.mul_self_le_mul_self (show 0 ≤ (d:Int)*r by omega) dr.2
  rw [show 5*P*(5*P) = 25*(P*P) by rw [show (25:Int)=5*5 by decide]; ac_rfl] at sq
  rw [show (10:Int)^6 = 1000000 by decide] at floor
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul] at floor
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul,show ((2:Nat):Int) = 2 from rfl]
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos hr hr)
  rw [show 2*(d:Int)*d*(r*r) = 2*((d:Int)*r*(d*r)) by ac_rfl]
  have := Int.mul_pos (show 0 < P by omega) (show 0 < P by omega)
  omega

/-- Any crossed threshold at most twice P admits an overlap in [T-r,T). -/
theorem LocalMinimum.cross_window (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 2 ≤ k) (hr : 0 < r) (width : 100*r ≤ (per A:Int))
    (floor : 10^6*(per A:Int)^2 ≤ (k:Int)*r^2)
    (v low high : Fin n) (T : Int) (bound : T ≤ 2*(per A:Int))
    (hl : (overlapNum A low v:Int) < T) (hh : T ≤ (overlapNum A high v:Int)) :
    ∃ s, T-r ≤ (overlapNum A s v:Int) ∧ (overlapNum A s v:Int) < T := by
  obtain ⟨d,hd,dk,dr⟩ := endpoint_precision _ hr width floor
  obtain ⟨s,_,ls,_,_,_,h⟩ := hm.cross_level hq hk dk v low high 1 T.toNat
    (by rw [Nat.one_mul]; omega) (by rw [Nat.one_mul]; omega)
  rw [Nat.one_mul] at ls h
  have g := Int.ofNat_le.mpr h
  rw [Int.natCast_mul,Int.natCast_mul,Int.ofNat_sub hd,Int.toNat_of_nonneg (by omega),
    show ((2:Nat):Int) = 2 from rfl, Int.sub_mul] at g
  refine ⟨s,?_,by omega⟩
  apply Int.le_of_mul_le_mul_left _ (show 0 < (d:Int) by omega)
  rw [Int.mul_sub]
  omega

/-- The extreme column selects a side of the overlap level. A short
crossing reaches the chosen annulus without a global support band. -/
theorem large_endpoint (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 8 ≤ k) (hi : 0 < A u i) (hb : 0 < b)
    (scale : 16*(per A:Int) ≤ (k:Int)*b)
    (cell : (k:Int)*minor A [u] [i] = (per A:Int)+b ∨
            (k:Int)*minor A [u] [i] = (per A:Int)-b)
    (hr : 0 < r) (big : 100*r ≤ b) (width : 100*r ≤ (per A:Int))
    (floor : 10^6*(per A:Int)^2 ≤ (k:Int)*r^2) :
    ∃ s, ((k:Int)*minor A [u] [i] = (per A:Int)+b ∧ r ≤ -level A u s ∧ -level A u s ≤ 2*r) ∨
      ((k:Int)*minor A [u] [i] = (per A:Int)-b ∧ r ≤ level A u s ∧ level A u s ≤ 2*r) := by
  have diag : overlapNum A u u = per A := (laplace_row A u).symm
  have edge := extreme_level hm hq hk hi hb scale cell
  dsimp only at edge
  rcases edge with ⟨pos,t,ht⟩ | ⟨neg,t,ht⟩
  · obtain ⟨s,lo,up⟩ := hm.cross_window hq (by omega) hr width floor u t u
      ((per A:Int)-r) (by omega) (by omega) (by omega)
    refine ⟨s,Or.inl ⟨pos,?_⟩⟩
    unfold level
    omega
  · obtain ⟨s,lo,up⟩ := hm.cross_window hq (by omega) hr width floor u u t
      ((per A:Int)+2*r) (by omega) (by omega) (by omega)
    refine ⟨s,Or.inr ⟨neg,?_⟩⟩
    unfold level
    omega

end Minc
