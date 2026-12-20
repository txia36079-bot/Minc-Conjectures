import PathScale
import DirectionStart
import GridBound

namespace Minc.Path
open Kernel Grid
variable {n k q ℓ : Nat} {A : Matrix n} {U V : List (Fin n)} {h e r : Int}

theorem initial (groups : GroupRows A U V ℓ h r)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (he : h ≤ e) (er : e ≤ r) (pos : 0 < e) (width : 1000*r ≤ (per A:Int))
    (floor : (per A:Int)*per A ≤ (k:Int)*(e*e))
    (i : Index n) (hi : valid (U++V) i) :
    Grid.bounded (10^33 * scale A U V e r i) (value A A i) := by
  have liftFloor (x : Int) (ex : e ≤ x) :
      (per A:Int)*per A ≤ (k:Int)*(x*x) := by
    apply Int.le_trans floor
    apply Int.mul_le_mul_of_nonneg_left _ (Int.ofNat_nonneg _)
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left ex (by omega))
      (Int.mul_le_mul_of_nonneg_right ex (by omega))
  have liftBand {u v : Fin n} {x : Int} (b : InBand A h u v) (hx : h ≤ x) :
      InBand A x u v := by unfold InBand at *; omega
  have reg : RowRegion A k r (fun u => u ∈ U ++ V) := by
    refine ⟨by omega,width,liftFloor r er,?_⟩
    intro u v hu hv
    rcases List.mem_append.mp hu with a|a <;> rcases List.mem_append.mp hv with b|b
    · exact liftBand (groups.left_close _ a _ b) (by omega)
    · exact (groups.across _ a _ b).1
    · exact (groups.across _ b _ a).2
    · exact liftBand (groups.right_close _ a _ b) (by omega)
  have rad (u v : Fin n) : e ≤ radius U V e r u v := by unfold radius; split <;> omega
  have pair (u v : Fin n) (hu : u ∈ U ++ V) (hv : v ∈ U ++ V) :
      InBand A (radius U V e r u v) u v ∧ InBand A (radius U V e r u v) v u := by
    unfold radius
    split
    · rename_i hmem
      rcases hmem with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨liftBand (groups.left_close _ a _ b) he,liftBand (groups.left_close _ b _ a) he⟩
      · exact ⟨liftBand (groups.right_close _ a _ b) he,liftBand (groups.right_close _ b _ a) he⟩
    · exact ⟨reg.band _ _ hu hv,reg.band _ _ hv hu⟩
  cases i with
  | mass =>
    simp only [Grid.bounded,scale,value]
    norm_cast
    omega
  | grad a u v =>
    obtain ⟨ha,hu,hv,uv⟩ := hi
    have aux : ∃ w ∈ U ++ V, a ≠ w := by
      by_cases h : a = u
      · exact ⟨v,hv,h ▸ uv⟩
      exact ⟨u,hu,h⟩
    obtain ⟨w,hw,aw⟩ := aux
    obtain ⟨b,c⟩ := pair u v hu hv
    have re := rad u v
    have h := (direction_start hm hk budget reg hu hv ha hw uv aw b c (by omega)
      (liftFloor _ re)).2.2
    simp only [Grid.bounded,scale,value,dir]
    have up := Int.mul_le_mul_of_nonneg_right (show (10:Int)^16 ≤ 10^33 by decide)
      (show 0 ≤ radius U V e r u v by omega)
    rw [Int.neg_mul] at h
    omega
  | form a b u v =>
    obtain ⟨ha,hb,hu,hv,ab,uv⟩ := hi
    obtain ⟨p,c⟩ := pair u v hu hv
    have re := rad u v
    have h := direction_start hm hk budget reg hu hv ha hb uv ab p c (by omega)
      (liftFloor _ re)
    simpa only [Grid.bounded,scale,value,dir,Int.mul_assoc,Int.neg_mul] using And.intro h.1 h.2.1
end Minc.Path
