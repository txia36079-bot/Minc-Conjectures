import PathWidth
import GroupDescent
import SmallSelection
import LargeGap
import LargeGroups
import LargeParams

namespace Minc
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private def inverseRatio (C : Nat) := 310*310*(1000*(200*C))*(1000*(200*C))

private theorem rescale_gap (C : Nat) (r G : Int)
    (gap : r*r ≤ (1000*(200*(C:Int)))*(1000*(200*(C:Int)))*G) :
    310*r*(310*r) ≤ (inverseRatio C : Int)*G := by
  have g := Int.mul_le_mul_of_nonneg_left gap (show (0:Int) ≤ 310*310 by decide)
  unfold inverseRatio
  simp only [Int.natCast_mul, show ((310:Nat):Int)=310 by decide,
    show ((1000:Nat):Int)=1000 by decide, show ((200:Nat):Int)=200 by decide]
  simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using g

theorem extreme_of_groups_at (W : Nat) (hw : 1000 ≤ W) (drop : GroupDescentAt W) : ExtremeDescent := by
  intro q hq
  obtain ⟨M,D,hM,hD,small⟩ := drop (10^18) (by decide)
  obtain ⟨C,K,hC,wc,pK,select⟩ := small_selection_width q M D W hq hM hD hw
  have pr : 0 < inverseRatio C := by
    unfold inverseRatio
    repeat first | apply Nat.mul_pos | omega
  obtain ⟨B,F,hB,hF,large⟩ := drop (inverseRatio C) pr
  obtain ⟨J,pJ,params⟩ := large_params_width C B F q W hC hB hF hw wc
  refine ⟨K+J+q*3+10^200,by omega,?_⟩
  intro k n hk hn A hm u i b hi hb supp cell fifth
  have pk : 8 ≤ k := by omega
  have budget : q*3 ≤ k := by omega
  by_cases narrow : (C:Int)*b ≤ (per A:Int)
  · obtain ⟨ℓ,h,X,V,s,sv,ux,pos,cost,cap,ph,tiny,lo,up,gap,g⟩ :=
      select k n (by omega) hn A hm u i b hi hb supp cell fifth narrow
    have width := Int.le_trans (Int.mul_le_mul_of_nonneg_right
      (show (W:Int) ≤ C by omega) (Int.le_of_lt hb)) narrow
    have upper := Int.le_trans up (Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_right (show (M:Int)+1 ≤ 400000*M by omega)
        (Int.ofNat_nonneg (per A))) (Int.ofNat_nonneg (per A)))
    obtain ⟨nd,len,size⟩ := g.budget pos cost
    exact ⟨X++V,nd,len,size,small hm pk hn budget g ux sv pos cost cap ph tiny width lo upper gap⟩
  have kp := hm.overlap_lower (by omega) (by omega) u u
  rw [show overlapNum A u u = per A from (laplace_row A u).symm] at kp
  obtain ⟨ℓ,d,r,h,pos,cost,cap,hd,ld,ph,wide,tiny,hr,big,width,top,kr,floor,lo,up⟩ :=
    params k (per A) b (by omega) (by omega) (by omega)
  have width0 := Int.le_trans (Int.mul_le_mul_of_nonneg_right (show (310000:Int) ≤ 310*W by omega) (Int.le_of_lt hr)) width
  rw [Int.mul_comm 310,Int.mul_assoc] at width
  have scale := (extreme_scale k (per A) b (by omega) (by omega) hb (by omega) fifth).1
  obtain ⟨s,sep,gap⟩ := large_gap hm (by omega) pk hi hb scale cell hr big (by omega)
    floor (by omega) top
  have tiny' := Int.le_trans (Int.mul_le_mul_of_nonneg_right
    (show (10:Int) ≤ F by omega) (Int.le_of_lt ph)) tiny
  have len : ℓ ≤ n := by
    have := Nat.mul_le_mul_right (2*ℓ) hq
    omega
  obtain ⟨X,V,ux,sv,g⟩ := large_groups hm pk hn budget hd ℓ pos len h ld wide hr width0 kr ph tiny' sep
  obtain ⟨nd,nl,size⟩ := g.budget pos cost
  exact ⟨X++V,nd,nl,size,large hm pk hn budget g ux sv pos cost cap ph (by omega)
    width lo up (rescale_gap C r _ gap)⟩

theorem extreme_of_groups (drop : GroupDescent) : ExtremeDescent :=
  extreme_of_groups_at 1000 (by decide) drop

theorem of_group_descent (drop : GroupDescent) : SparseDescent ∧ LargeDegree :=
  of_extreme_descent (extreme_of_groups drop)

end Minc
