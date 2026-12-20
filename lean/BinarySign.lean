import BinaryEval

namespace Minc.Stable
variable {n : Nat}

def BinarySign (m : Nat) (F : Nat → Nat) : Prop :=
  ∀ X : GI, 0 < X.im → ∀ Y : Int, 0 < Y →
    GI.cross (binary (m-1) (fun i => F (i+1)) X (GI.real Y))
      (binary m F X (GI.real Y)) ≤ 0

theorem binary_sign (A : Matrix n) (rs cs : List (Fin n)) (a b : Fin n) (m : Nat)
    (hc : cs.Nodup) (len : cs.length = rs.length+m) (pos : 0 < m) :
    BinarySign m (countValue A rs cs a b m) := by
  cases m with
  | zero => omega
  | succ m =>
    intro X hx Y _
    let z := fun j => X*GI.real (A a j)+GI.real Y*GI.real (A b j)
    have hz (j : Fin n) (_ : j ∈ cs) : 0 ≤ (z j).im := by
      simpa [z,GI.add_im,GI.mul_im] using Int.mul_nonneg (Int.le_of_lt hx) (Int.ofNat_nonneg (A a j))
    have sign := boundary_nonpos A rs cs hc (by omega) z hz a
    have ea (i : Nat) (_hi : i ≤ m) :
        countValue A rs cs a b (m+1) (i+1) = countValue A (a::rs) cs a b m i := by
      unfold countValue
      rw [List.replicate_succ,Nat.succ_sub_succ_eq_sub,List.cons_append,List.cons_append]
      exact expand_perm A _ _ cs hc List.perm_middle.symm
    rw [Nat.add_sub_cancel,binary_congr m _ _ X (GI.real Y) ea,
      binary_eval A _ _ _ _ _ _ _ hc (by rw [List.length_cons]; omega),
      binary_eval A _ _ _ _ _ _ _ hc len,GI.cross_real_mul,GI.cross_swap,
      GI.cross_real_mul,GI.cross_swap]
    simp only [Int.mul_neg,Int.neg_neg]
    have h := Int.mul_le_mul_of_nonneg_left sign (Int.ofNat_nonneg (factorial (m+1)))
    have g := Int.mul_le_mul_of_nonneg_left h (Int.ofNat_nonneg (factorial m))
    simpa only [Int.mul_zero] using g
end Minc.Stable
