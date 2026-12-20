import PathComplete

namespace Minc.Path
open Grid Kernel
set_option exponentiation.threshold 1000
variable {n k q ℓ W : Nat} {A B : Matrix n} {U V : List (Fin n)}
  {e r T L : Int} {a b : Fin n}

theorem grad_overlap (B : Matrix n) (a b : Fin n) (ab : a ≠ b) :
    gradient B b (dir B a b) = (overlapNum B b a:Int) - per B := by
  let G := background B b a
  rw [← h_gradient B b a ab.symm]
  change G.K (row B a) (Schur.diff 1 1 (row B a) (row B b)) = _
  rw [G.symm,G.lin,Int.one_mul,Int.one_mul,G.symm (row B b) (row B a)]
  simp only [G,background_eval,background_ss B b a ab.symm,background_su B b a ab.symm]

theorem Conditions.end_grad_one (h : Conditions A U V k q ℓ W e r L)
    (ht : 1000 ≤ T) (tl : T ≤ L) (drift : Drift A B U V e r T U.length)
    (table : B = meanPath A U V 1 1) (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b) :
    let Q := (U.length:Int)^n
    bounded (10^40*Q*r) (T*(((overlapNum B b a:Int)-per B)-Q*((overlapNum A b a:Int)-per A))) := by
  intro Q
  let c := (U.length:Int)
  have pc : 0 < c := by unfold c; have := h.groups.left_size; have := h.size; omega
  let m := ((List.finRange n).erase b).length
  have eq : Q = c*c^m := by
    have len : n = m+1 := by unfold m; rw [List.length_erase_of_mem (Laplace.member b),List.length_finRange]; omega
    exact (congrArg (fun l : Nat => c^l) len).trans (by rw [Int.pow_succ,Int.mul_comm])
  have pq : 0 < Q := Int.pow_pos pc
  have pr := h.pr
  have te := Int.le_trans (Int.mul_le_mul_of_nonneg_right tl (Int.le_of_lt h.positive)) h.separation
  let F := gradient B b
  have zero : F (fun _ => 0) = 0 := by
    unfold F gradient
    generalize List.finRange n = l
    induction l <;> simp_all only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
      Int.zero_mul,Int.add_zero,Int.zero_add]
  have add (x y) : F (fun i => x i + y i) = F x + F y := by
    unfold F gradient
    generalize List.finRange n = l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [Int.add_mul] at ih
      simp only [List.map_cons,List.sum_cons,Int.add_mul,ih]
      omega
  have err (i : Fin n) (hi : i ∈ U++V) :
      bounded (10^34*(Q*r)) (T*(F (row B i)-c*F (row A i))) := by
    obtain ⟨X,side,hx⟩ : ∃ X, (X = U ∨ X = V) ∧ i ∈ X := by
      rcases List.mem_append.mp hi with hu|hv
      · exact ⟨U,.inl rfl,hu⟩
      · exact ⟨V,.inr rfl,hv⟩
    have len : X.length = U.length := by
      rcases side with rfl|rfl
      · rfl
      · exact h.groups.right_size.trans h.groups.left_size.symm
    have mem : X ⊆ U++V := by
      rcases side with rfl|rfl
      · exact fun _ x => List.mem_append.mpr (.inl x)
      · exact fun _ x => List.mem_append.mpr (.inr x)
    have bnd (j) (hj : j ∈ X) (l) (hl : l ∈ X) (jl : j ≠ l) :
        bounded (10^34*e*c^m) (F (dir A j l)) := by
      have rad : radius U V e r j l = e := by
        rcases side with rfl|rfl
        · exact if_pos (.inl ⟨hj,hl⟩)
        · exact if_pos (.inr ⟨hj,hl⟩)
      have g := h.box drift ht pc (.grad b j l) ⟨hb,mem hj,mem hl,jl⟩
      rw [scale,rad] at g
      exact g
    have g := mean_delta_bound F zero add A X _ (Int.le_of_lt (Int.mul_pos
      (Int.mul_pos (show (0:Int)<10^34 by decide) h.positive) (Int.pow_pos pc))) bnd i hx
    let G := background B b a
    have roweq : meanDelta A X i = Schur.diff 1 c (row B i) (row A i) := by
      funext j
      simp only [meanDelta,Schur.diff,row,table,meanPath_end A 1 h.groups.distinct side hx,
        Nat.one_mul,Int.one_mul,len,c]
    have geq : F (meanDelta A X i) = F (row B i)-c*F (row A i) := by
      unfold F
      simp only [roweq,← h_gradient B b a ab.symm]
      change G.K (row B a) _ = G.K (row B a) _ - c*G.K (row B a) _
      rw [G.symm,G.lin,Int.one_mul,G.symm (row B i),G.symm (row A i)]
    rw [geq,len] at g
    have lim : T*(c*(10^34*e*c^m)) ≤ 10^34*(Q*r) := by
      rw [show T*(c*(10^34*e*c^m)) = 10^34*(Q*(T*e)) by rw [eq]; ac_rfl]
      exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left te (Int.le_of_lt pq)) (by decide)
    have l := Int.mul_le_mul_of_nonneg_left g.1 (show 0 ≤ T by omega)
    rw [Int.mul_neg] at l
    exact ⟨Int.le_trans (Int.neg_le_neg lim) l, Int.le_trans
      (Int.mul_le_mul_of_nonneg_left g.2 (by omega)) lim⟩
  have diff (C : Matrix n) : F (dir C a b) = F (row C a)-F (row C b) := by
    have g := add (dir C a b) (row C b)
    rw [show (fun i => dir C a b i + row C b i) = row C a by funext i; simp [dir,Schur.diff]] at g
    omega
  have z := drift (.grad b a b) ⟨hb,ha,hb,ab⟩
  change bounded (radius U V e r a b*c^m) (T*(F (dir A a b)-c^m*gradient A b (dir A a b))) at z
  have rad : radius U V e r a b ≤ r := by unfold radius; split; exact h.er; exact Int.le_refl _
  have lim : c*(radius U V e r a b*c^m) ≤ Q*r := by
    rw [eq,Int.mul_left_comm,Int.mul_comm (radius _ _ _ _ _ _)]
    exact Int.mul_le_mul_of_nonneg_left rad (Int.le_of_lt (Int.mul_pos pc (Int.pow_pos pc)))
  have l := Int.mul_le_mul_of_nonneg_left z.1 (Int.le_of_lt pc)
  have u := Int.mul_le_mul_of_nonneg_left z.2 (Int.le_of_lt pc)
  rw [Int.mul_neg] at l
  have g := And.intro (Int.le_trans (Int.neg_le_neg lim) l) (Int.le_trans u lim)
  have x := err a ha
  have y := err b hb
  rw [← grad_overlap B a b ab,← grad_overlap A a b ab]
  change bounded _ (T*(F (dir B a b)-Q*gradient A b (dir A a b)))
  rw [diff]
  rw [diff,Int.mul_left_comm c T,Int.mul_sub,← Int.mul_assoc c (c^m),← eq] at g
  simp only [bounded,Int.mul_sub,Int.mul_assoc (10^40)] at x y g ⊢
  omega

theorem Conditions.end_gradient (h : Conditions A U V k q ℓ W e r L)
    (_hw : 10^500 ≤ W) (ht : 1000 ≤ T) (tl : T ≤ L)
    (drift : Drift A B U V e r T U.length) (table : B = meanPath A U V 1 1)
    (ha : a ∈ U) (hb : b ∈ V) :
    let Q := (U.length:Int)^n
    bounded (10^40*Q*r) (T*(((overlapNum B b a:Int)-per B)-Q*((overlapNum A b a:Int)-per A))) ∧
    bounded (10^40*Q*r) (T*(((overlapNum B a b:Int)-per B)-Q*((overlapNum A a b:Int)-per A))) := by
  have ab : a ≠ b := (List.pairwise_append.mp h.groups.distinct).2.2 a ha b hb
  have x : a ∈ U++V := List.mem_append.mpr (.inl ha)
  have y : b ∈ U++V := List.mem_append.mpr (.inr hb)
  exact ⟨h.end_grad_one ht tl drift table x y ab,h.end_grad_one ht tl drift table y x ab.symm⟩
end Minc.Path
