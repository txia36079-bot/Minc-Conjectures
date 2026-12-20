import WeightUpper

namespace Minc
open Kernel

private theorem near_weight (P m U d D X : Int)
    (hp : 0 < P) (nn : 0 ≤ m) (width : 1000*m ≤ P)
    (hu : -m ≤ U-P ∧ U-P ≤ m) (hd : -m ≤ d-P ∧ d-P ≤ m)
    (hx : 0 ≤ X) (cap : X ≤ 4*D)
    (coord : -(20*m*(U*X)) ≤ P*(U*X-d*D) ∧ P*(U*X-d*D) ≤ 20*m*(U*X)) :
    -(200*m*D) ≤ P*(X-D) ∧ P*(X-D) ≤ 200*m*D := by
  have hn : 0 ≤ D := by omega
  have mD := Int.mul_nonneg nn hn
  have mX := Int.mul_le_mul_of_nonneg_left cap nn
  rw [Int.mul_left_comm m 4] at mX
  have l := Int.mul_le_mul_of_nonneg_right hu.1 hx
  have r := Int.mul_le_mul_of_nonneg_right hu.2 hx
  have p := Int.mul_le_mul_of_nonneg_right hd.1 hn
  have q := Int.mul_le_mul_of_nonneg_right hd.2 hn
  rw [Int.neg_mul,Int.sub_mul] at l p
  rw [Int.sub_mul] at r q
  have lim := Int.mul_le_mul_of_nonneg_right (show U ≤ 2*P by omega) hx
  have lim' := Int.mul_le_mul_of_nonneg_left lim nn
  have big := Int.mul_le_mul_of_nonneg_left mX (Int.le_of_lt hp)
  rw [Int.mul_assoc 2, Int.mul_left_comm m 2, Int.mul_left_comm m P] at lim'
  rw [Int.mul_left_comm P 4] at big
  have pos := Int.mul_nonneg (Int.le_of_lt hp) mD
  rw [Int.mul_assoc 20] at coord
  have low : -(160*(m*D)) ≤ U*X-d*D := by
    apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_neg, Int.mul_left_comm P 160]
    omega
  have high : U*X-d*D ≤ 160*(m*D) := by
    apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_left_comm P 160]
    omega
  rw [Int.mul_sub, Int.mul_assoc 200]
  omega

variable {n k q : Nat} {A : Matrix n} {u s t : Fin n} {m : Int}

theorem BandTriple.weight_close (ht : BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (width : 1000*m ≤ (per A : Int)) (i : Fin n)
    (D b : Int) (hb : 0 < b ∧ b*gNum A u s t i = D) :
    -(200*m*D) ≤ (per A:Int)*(b*minor A [u] [i]-D) ∧
      (per A:Int)*(b*minor A [u] [i]-D) ≤ 200*m*D := by
  have coord := ht.coordinate hm hk budget i
  dsimp only [rowTilt,rowCross] at coord
  rw [g_contract A u s t i ht.ut.symm ht.st.symm] at coord
  have lo := Int.mul_le_mul_of_nonneg_left coord.1 (Int.le_of_lt hb.1)
  have hi := Int.mul_le_mul_of_nonneg_left coord.2 (Int.le_of_lt hb.1)
  apply near_weight (per A) m (overlapNum A u t) (overlapNum A u s) D _
    (Int.ofNat_pos.mpr (per_pos A hm.1 (by omega))) ht.nonneg width ht.b ht.a
    (Int.mul_nonneg (Int.le_of_lt hb.1) (Int.ofNat_nonneg _))
    (ht.weight_upper hm hk budget width i D b hb)
  rw [← hb.2]
  simpa only [gNum, Int.mul_neg, Int.mul_sub, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm] using And.intro lo hi

end Minc
