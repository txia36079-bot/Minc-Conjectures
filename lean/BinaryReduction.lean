import BinaryDrop

namespace Minc
open Stable

theorem two_point_of_binary (h : BinaryDrop) : TwoPointDrop := by
  intro R hr
  obtain ⟨M,hm,drop⟩ := h R hr
  refine ⟨M,hm,?_⟩
  intro n ℓ B U V a b d nd lu lv ha hb u v pd wd ab ba gap size
  let cs := List.finRange n
  let rs := cs.filter (fun i => !(U++V).contains i)
  let F := countValue B rs cs a b (2*ℓ)
  have pos : 0 < ℓ := by rw [← lu]; exact List.length_pos_of_mem ha
  obtain ⟨len,mid,up,lo⟩ := two_point_center nd lu lv ha hb u v
  have x : F ℓ = per B := by
    unfold F countValue
    rw [show 2*ℓ-ℓ = ℓ by omega]
    exact mid.symm
  have y : F (ℓ+1) = overlapNum B b a := by
    unfold F countValue
    rw [show 2*ℓ-(ℓ+1) = ℓ-1 by omega]
    exact up.symm
  have z : F (ℓ-1) = overlapNum B a b := by
    unfold F countValue
    rw [show 2*ℓ-(ℓ-1) = ℓ+1 by omega]
    exact lo.symm
  have sign := binary_sign B rs cs a b (2*ℓ) (range_nd n) len.symm (by omega)
  have q := drop ℓ F d pos sign pd (by rw [x]; exact wd)
    (by rw [x,y]; exact ba) (by rw [x,z]; exact ab) (by rw [x,z,y]; exact gap)
    (by rw [x]; exact size)
  rw [x] at q
  have pool : GI.real (per (pooledMatrix B (U++V))) =
      GI.real ((ℓ:Int)^(2*ℓ)) * binary (2*ℓ) F (GI.real 1) (GI.real 1) := by
    unfold F
    rw [two_point_pool nd lu lv u v,binary_eval B rs cs a b _ _ _ (range_nd n) len.symm,
      Int.natCast_mul,Int.natCast_pow,GI.real_mul,GI.mul_assoc]
    simp only [GI.real_one,GI.one_mul]
    rfl
  have e := congrArg GI.re pool
  simp only [GI.mul_re,GI.real_re,GI.real_im,Int.zero_mul,Int.sub_zero] at e
  have l : (U++V).length = 2*ℓ := by rw [List.length_append,lu,lv]; omega
  rw [l]
  apply Int.ofNat_lt.mp
  simp only [Int.natCast_mul,Int.natCast_pow,e]
  have pow (m : Nat) : ((2:Int)*ℓ)^m = 2^m*(ℓ:Int)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Int.pow_succ,ih,Int.pow_succ,Int.pow_succ]; ac_rfl
  change 4*((ℓ:Int)^(2*ℓ)*(binary (2*ℓ) F (GI.real 1) (GI.real 1)).re) <
    (per B:Int)*((2:Int)*ℓ)^(2*ℓ)
  rw [pow,← Int.mul_assoc (per B:Int),Int.mul_left_comm,Int.mul_comm ((ℓ:Int)^(2*ℓ))]
  exact Int.mul_lt_mul_of_pos_right q (Int.pow_pos (Int.ofNat_pos.mpr pos))

theorem of_binary (h : BinaryDrop) : SparseDescent ∧ LargeDegree :=
  of_two_point (two_point_of_binary h)

end Minc
