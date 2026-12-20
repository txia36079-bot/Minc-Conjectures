import Euler
import Boundary
import BinaryFactorial

namespace Minc.Stable
open DegreeSum
variable {n : Nat}

def binary : Nat → (Nat → Nat) → GI → GI → GI
  | 0, F, _, _ => GI.real (F 0)
  | m+1, F, X, Y => X*binary m (fun i => F (i+1)) X Y + Y*binary m F X Y

def countValue (A : Matrix n) (rs cs : List (Fin n)) (a b : Fin n) (m i : Nat) :=
  expand A (List.replicate i a ++ List.replicate (m-i) b ++ rs) cs

theorem binary_congr (m : Nat) (F G : Nat → Nat) (X Y : GI)
    (h : ∀ i, i ≤ m → F i = G i) : binary m F X Y = binary m G X Y := by
  induction m generalizing F G with
  | zero => rw [binary,binary,h 0 (by omega)]
  | succ m ih =>
    rw [binary,binary,ih (fun i => F (i+1)) (fun i => G (i+1)) (fun i hi => h _ (by omega)),
      ih F G (fun i hi => h i (by omega))]

theorem expand_perm (A : Matrix n) (rs ss cs : List (Fin n)) (hc : cs.Nodup)
    (p : rs.Perm ss) : expand A rs cs = expand A ss cs := by
  induction rs generalizing ss cs with
  | nil => have h : ss.length = 0 := p.length_eq.symm; simp at h; rw [h]
  | cons r rs ih =>
    have m := p.mem_iff.mp (show r ∈ r::rs by simp)
    have q := p.erase r
    rw [List.erase_cons_head] at q
    rw [expand,expand_row A ss cs r m hc]
    congr 2
    funext i
    rw [ih _ _ (hc.erase i) q]

private theorem cast_sum (cs : List (Fin n)) (f : Fin n → Nat) :
    GI.real ((cs.map f).sum : Int) = GI.sum cs (fun i => GI.real (f i)) := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    rw [List.map_cons,List.sum_cons,Int.natCast_add,GI.real_add,ih]
    rfl

theorem poly_full (A : Matrix n) (z : Fin n → GI) (rs cs : List (Fin n))
    (len : cs.length = rs.length) : GI.real (expand A rs cs) = poly A z rs cs := by
  induction rs generalizing cs with
  | nil => simp at len; subst cs; rfl
  | cons r rs ih =>
    rw [expand,cast_sum,poly]
    apply sum_on
    intro i hi
    rw [Int.natCast_mul,GI.real_mul,ih _ (by rw [List.length_erase_of_mem hi,len,List.length_cons]; omega)]

theorem binary_eval (A : Matrix n) (rs cs : List (Fin n)) (a b : Fin n) (m : Nat)
    (X Y : GI) (hc : cs.Nodup) (len : cs.length = rs.length+m) :
    binary m (countValue A rs cs a b m) X Y =
      GI.real (factorial m)*poly A (fun j => X*GI.real (A a j)+Y*GI.real (A b j)) rs cs := by
  let z := fun j => X*GI.real (A a j)+Y*GI.real (A b j)
  induction m generalizing rs with
  | zero =>
    simp only [binary,countValue,Nat.sub_zero,List.replicate_zero,List.nil_append,
      factorial,Int.natCast_one,GI.real_one,GI.one_mul]
    exact poly_full A z rs cs len
  | succ m ih =>
    have ea (i : Nat) (_hi : i ≤ m) :
        countValue A rs cs a b (m+1) (i+1) = countValue A (a::rs) cs a b m i := by
      unfold countValue
      rw [List.replicate_succ,Nat.succ_sub_succ_eq_sub,List.cons_append,List.cons_append]
      exact expand_perm A _ _ cs hc List.perm_middle.symm
    have eb (i : Nat) (hi : i ≤ m) :
        countValue A rs cs a b (m+1) i = countValue A (b::rs) cs a b m i := by
      unfold countValue
      rw [show m+1-i=m-i+1 by omega,List.replicate_succ']
      simp only [List.append_assoc,List.singleton_append]
    rw [binary,binary_congr m _ _ X Y ea,binary_congr m _ _ X Y eb,
      ih (a::rs) (by rw [List.length_cons]; omega),
      ih (b::rs) (by rw [List.length_cons]; omega),factorial,Int.natCast_mul,GI.real_mul,
      GI.mul_assoc,GI.mul_left_comm X,GI.mul_left_comm Y,← GI.mul_add,
      euler_degree A z rs cs hc (m+1) len]
    rw [poly,poly,← sum_factor,← sum_factor,← sum_plus]
    simp only [z,GI.add_mul,GI.mul_assoc]

end Minc.Stable
