import BinaryFactorial
import Descent
import Euler
import Update
namespace Minc.Stable
open DegreeSum
variable {n : Nat}

private theorem pool_sum (cs : List (Fin n)) (f : Fin n → Nat) :
    GI.real ((cs.map f).sum : Int) = GI.sum cs (fun i => GI.real (f i)) := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    rw [List.map_cons,List.sum_cons,Int.natCast_add,GI.real_add,ih]
    rfl

private theorem exact_poly (A : Matrix n) (z : Fin n → GI) (rs cs : List (Fin n))
    (len : rs.length = cs.length) :
    GI.real (expand A rs cs) = poly A z rs cs := by
  induction rs generalizing cs with
  | nil => cases cs with
    | nil => rfl
    | cons => simp at len
  | cons r rs ih =>
    rw [expand,pool_sum,poly]
    apply sum_on
    intro j hj
    rw [Int.natCast_mul,GI.real_mul,ih _ (by rw [List.length_erase_of_mem hj];simp at len;omega)]

private theorem pool_contract (A B : Matrix n) (z : Fin n → GI) (m : Nat)
    (W rs cs : List (Fin n)) (nd : W.Nodup) (nr : rs.Nodup) (nc : cs.Nodup)
    (sub : W ⊆ rs) (len : rs.length = cs.length)
    (inside : ∀ r ∈ W, ∀ j, GI.real (A r j) = GI.real m*z j)
    (outside : ∀ r ∈ rs, r ∉ W → A r = B r) :
    let R := rs.filter fun i => !W.contains i
    cs.length = R.length + W.length ∧
    GI.real (expand A rs cs) = GI.real ((m^W.length*factorial W.length : Nat):Int)*poly B z R cs := by
  induction W generalizing rs cs with
  | nil =>
    simp only [List.contains_nil,Bool.not_false,show rs.filter (fun _ => true) = rs from List.filter_eq_self.mpr (by simp),List.length_nil,Nat.add_zero,
      Nat.pow_zero,factorial,Nat.one_mul,Int.natCast_one,GI.real_one,GI.one_mul]
    exact ⟨len.symm, by rw [Update.same rs cs (A:=B) (B:=A) (fun r hr => outside r hr (by simp)),exact_poly B z _ _ len]⟩
  | cons r W ih =>
    intro R
    have hr := sub (List.mem_cons_self (a:=r) (l:=W))
    have ss : W ⊆ rs.erase r := by
      intro i hi
      have ne : i ≠ r := fun e => (List.nodup_cons.mp nd).1 (e ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hi))
    have eq : R = (rs.erase r).filter fun i => !W.contains i := by
      unfold R
      rw [nr.erase_eq_filter,List.filter_filter]
      apply List.filter_congr
      intro i _
      by_cases h : i = r <;> simp [List.contains_cons,h,Ne.symm]
    have step (j) (hj : j ∈ cs) := ih (rs.erase r) (cs.erase j) (List.nodup_cons.mp nd).2
      (nr.erase r) (nc.erase j) ss
      (by rw [List.length_erase_of_mem hr,List.length_erase_of_mem hj,len])
      (fun i hi => inside i (List.mem_cons_of_mem _ hi))
      (fun i hi h => outside i (List.mem_of_mem_erase hi) (by
        have ne : i ≠ r := fun e => nr.not_mem_erase (e ▸ hi)
        simp [ne,h]))
    have lc : 0 < cs.length := len ▸ List.length_pos_of_mem hr
    obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos lc
    have l := (step j hj).1
    rw [List.length_erase_of_mem hj,← eq] at l
    have size : cs.length = R.length + (r::W).length := by simp; omega
    refine ⟨size,?_⟩
    rw [expand_row A rs cs r hr nc,pool_sum,List.length_cons,Nat.pow_succ,factorial,
      show m^W.length*m*(factorial W.length*(W.length+1)) =
        (m^W.length*factorial W.length)*m*(W.length+1) by ac_rfl,
      Int.natCast_mul,GI.real_mul,GI.mul_assoc,euler_degree B z R cs nc (W.length+1) size,
      ← sum_factor]
    apply sum_on
    intro i hi
    have g := (step i hi).2
    rw [← eq] at g
    rw [Int.natCast_mul,GI.real_mul,inside r (by simp),g,Int.natCast_mul,GI.real_mul]
    simp only [Int.natCast_mul,GI.real_mul,GI.mul_assoc,GI.mul_left_comm,GI.mul_comm]

theorem two_point_pool {ℓ : Nat} {B : Matrix n} {U V : List (Fin n)} {a b : Fin n}
    (nd : (U++V).Nodup) (lu : U.length = ℓ) (lv : V.length = ℓ)
    (hu : ∀ i ∈ U, B i = B a) (hv : ∀ j ∈ V, B j = B b) :
    GI.real (per (pooledMatrix B (U++V))) =
      GI.real ((ℓ^(2*ℓ)*factorial (2*ℓ):Nat):Int) *
      poly B (fun j => GI.real (B a j)+GI.real (B b j))
        ((List.finRange n).filter fun i => !(U++V).contains i) (List.finRange n) := by
  have same (W : List (Fin n)) (x : Fin n) (h : ∀ i ∈ W, B i = B x) (j : Fin n) :
      (W.map fun i => B i j).sum = W.length*B x j := by
    induction W with
    | nil => simp
    | cons i W ih =>
      rw [List.map_cons,List.sum_cons,h i (by simp),ih (fun l hl => h l (by simp [hl])),
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  have append (l t : List Nat) : (l++t).sum = l.sum+t.sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih,Nat.add_assoc]
  have len : (U++V).length = 2*ℓ := by rw [List.length_append,lu,lv];omega
  have h := pool_contract (pooledMatrix B (U++V)) B
    (fun j => GI.real (B a j)+GI.real (B b j)) ℓ (U++V) (List.finRange n)
    (List.finRange n) nd (range_nd n) (range_nd n) (fun i _ => Laplace.member i) rfl
    (by
      intro i hi j
      simp only [pooledMatrix,if_pos hi,List.map_append,append,same U a hu j,
        same V b hv j,lu,lv,Int.natCast_add,Int.natCast_mul,GI.real_add,GI.real_mul,GI.mul_add])
    (by intro i _ hi; funext j; simp [pooledMatrix,hi])
  simpa only [len] using h.2
end Minc.Stable
