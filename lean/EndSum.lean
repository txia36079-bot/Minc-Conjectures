import PathComplete
set_option exponentiation.threshold 1000
namespace Minc.Path
open Kernel Grid
variable {n k q ℓ W : Nat} {A B : Matrix n} {U V X : List (Fin n)}
  {e r T L : Int} {a b : Fin n}

private theorem bj (F : Schur.Form (Fin n)) (d : Fin n → Int) (D : Int) :
    (D*F.K (fun _ => 0) d = 0) ∧
    ∀ x y, D*F.K (fun i => x i+y i) d = D*F.K x d + D*F.K y d := by
  constructor
  · rw [show (fun _ : Fin n => (0:Int)) = Schur.diff 0 0 d d by funext i; simp [Schur.diff],F.lin]
    simp
  intro x y
  rw [show (fun i => x i+y i) = Schur.diff 1 (-1) x y by
    funext i; simp [Schur.diff,Int.neg_mul],F.lin]
  simp [Int.neg_mul,Int.mul_add]

private theorem endpoint_pair
    (s : Stage A B U V k q ℓ W 1 1 e r T L U.length)
    (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (side : X = U ∨ X = V) (i) (hi : i ∈ X) :
    let c := (U.length:Int)
    let P := (per A:Int)
    let F := background B a b
    let R := 10^71*(per B:Int)*e*r
    bounded R (P*P*(c*F.K (meanDelta A X i) (dir A a b))) ∧
    bounded R (P*P*F.K (meanDelta A X i) (dir B a b)) := by
  intro c P F R
  obtain ⟨sub,len,_,rad⟩ := s.group_data side
  have pe := Int.mul_pos (Int.mul_pos (show (0:Int)<10^71 by decide) s.pb) s.cond.positive
  have nn : 0 ≤ R := Int.le_of_lt (Int.mul_pos pe s.cond.pr)
  have bound (u) (hu : u ∈ U++V) (v) (hv : v ∈ U++V) :
      bounded R (c*(P*P)*F.K (dir A u v) (meanDelta A X i)) := by
    have p : ∀ l ∈ X, ∀ j ∈ X, l ≠ j →
        bounded R (c*c*(P*P)*F.K (dir A l j) (dir A u v)) := by
      intro l hl j hj _
      have h := s.pair ha hb ab (sub hl) (sub hj) hu hv
      rw [rad l hl j hj] at h
      rw [show c*c*(P*P) = (c*P)*(c*P) by ac_rfl,bounded_iff]
      apply Int.le_trans ((bounded_iff _ _).mp h)
      exact Int.mul_le_mul_of_nonneg_left (by unfold radius; split; exact s.cond.er; exact Int.le_refl _) (Int.le_of_lt pe)
    have h := mean_scaled (fun x => 1*F.K x (dir A u v))
      (bj F _ 1).1 (bj F _ 1).2 nn s.pc (N:=1) (by rw [len];simp)
      (Int.le_of_lt s.pc) (Int.le_refl _) (A:=A) (D:=P*P)
      (by simpa only [Int.one_mul] using p) hi
    simp only [Int.one_mul,Int.natCast_one,Int.mul_one] at h
    rw [F.symm,Int.mul_comm c,Int.mul_assoc]
    exact h
  constructor
  · rw [F.symm,Int.mul_left_comm,← Int.mul_assoc]
    exact bound a ha b hb
  have z := bj F (meanDelta A X i) (c*(P*P))
  have m := mean_path_bound (fun x => c*(P*P)*F.K x (meanDelta A X i)) z.1 z.2 A U V 1 1 s.cond.groups.distinct
    (s.cond.groups.left_size.trans s.cond.groups.right_size.symm) (by decide)
    R nn (fun u hu v hv _ => bound u hu v hv) a ha b hb
  dsimp only at m
  rw [← s.table,Int.natCast_one,Int.one_mul,Int.mul_assoc c,bounded_scaled_iff _ _ _ (Int.le_of_lt s.pc)] at m
  rw [F.symm,bounded_iff]
  exact Int.le_of_mul_le_mul_left m s.pc

private theorem self_dir (A : Matrix n) (a b : Fin n) (ab : a ≠ b) :
    (background A a b).K (dir A a b) (dir A a b) =
    (overlapNum A b a:Int)+overlapNum A a b-2*per A := by
  let F := background A a b
  unfold dir
  rw [F.lin,F.symm (row A a),F.symm (row A b),F.lin,F.lin,F.symm (row A a) (row A b)]
  simp only [F,background_eval,background_ss A a b ab,background_su A a b ab,
    background_uu A a b ab,Int.one_mul]
  omega

private theorem correct (F : Schur.Form (Fin n)) (d D x y : Fin n → Int) (c P R : Int)
    (eq : Schur.diff 1 c D d = Schur.diff 1 1 x y)
    (hx : bounded R (P*P*(c*F.K x d)) ∧ bounded R (P*P*F.K x D))
    (hy : bounded R (P*P*(c*F.K y d)) ∧ bounded R (P*P*F.K y D)) :
    bounded (4*R) (P*P*(F.K D D-c*c*F.K d d)) := by
  have a := congrArg (fun z => F.K z D) eq
  have b := congrArg (fun z => F.K z d) eq
  simp only [F.lin,Int.one_mul,F.symm d D] at a b
  have e : F.K D D-c*c*F.K d d = (F.K x D-F.K y D)+ (c*F.K x d-c*F.K y d) := by
    rw [← a,← Int.mul_sub,← b,Int.mul_sub,← Int.mul_assoc]
    omega
  rw [e,Int.mul_add,Int.mul_sub,Int.mul_sub]
  unfold bounded at hx hy ⊢
  omega

private theorem combine_end (P S Q T e r X Y Z : Int) (hp : 0 < P) (ht : 0 ≤ T)
    (hr : 0 < r) (hq : 0 < Q) (mass : 2*S ≤ 4*(P*Q)) (ps : 0 < S)
    (le : T*e ≤ r)
    (h : bounded (4*(10^71*S*e*r)) (P*P*(X-Y)))
    (d : bounded (Q*r*r) (T*P*(Y-Z))) :
    bounded (10^80*Q*r*r) (T*P*(X-Z)) := by
  have cap : T*(4*(10^71*S*e*r)) ≤ P*(10^73*Q*r*r) := by
    calc
      _ = 4*10^71*(S*(T*e)*r) := by ac_rfl
      _ ≤ 4*10^71*(S*r*r) := Int.mul_le_mul_of_nonneg_left
        (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt ps))
          (Int.le_of_lt hr)) (by decide)
      _ ≤ 4*10^71*(2*(P*Q)*r*r) := Int.mul_le_mul_of_nonneg_left
        (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right
          (by omega) (Int.le_of_lt hr)) (Int.le_of_lt hr)) (by decide)
      _ = (4*10^71*2)*(P*Q*r*r) := by ac_rfl
      _ ≤ 10^73*(P*Q*r*r) := Int.mul_le_mul_of_nonneg_right (by decide)
        (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos hp hq) hr) hr))
      _ = _ := by ac_rfl
  have b : bounded (10^73*Q*r*r) (T*P*(X-Y)) := by
    have l := Int.mul_le_mul_of_nonneg_left h.1 ht
    have u := Int.mul_le_mul_of_nonneg_left h.2 ht
    rw [Int.mul_neg] at l
    constructor <;> apply Int.le_of_mul_le_mul_left _ hp <;>
      rw [show P*(T*P*(X-Y)) = T*(P*P*(X-Y)) by ac_rfl]
    · rw [Int.mul_neg]; omega
    · omega
  have nn := Int.mul_pos (Int.mul_pos hq hr) hr
  simp only [bounded,Int.mul_sub,Int.mul_assoc (10^73),Int.mul_assoc (10^80),Int.mul_assoc Q] at b d nn ⊢
  omega

set_option maxHeartbeats 800000 in
theorem end_sum (h : Conditions A U V k q ℓ W e r L)
    (hw : 10^500 ≤ W) (ht : 1000 ≤ T) (tl : T ≤ L)
    (table : B = meanPath A U V 1 1) (drift : Drift A B U V e r T U.length)
    (ha : a ∈ U) (hb : b ∈ V) :
    let Q := (U.length:Int)^n
    bounded (10^80*Q*r*r)
      (T*per A*((overlapNum B b a:Int)+overlapNum B a b-2*per B -
        Q*((overlapNum A b a:Int)+overlapNum A a b-2*per A))) := by
  intro Q
  have s : Stage A B U V k q ℓ W 1 1 e r T L U.length :=
    ⟨h,table,by simp,drift,by decide,by decide,ht,hw⟩
  have ha' := List.mem_append.mpr (Or.inl ha : a ∈ U ∨ a ∈ V)
  have hb' := List.mem_append.mpr (Or.inr hb : b ∈ U ∨ b ∈ V)
  have ab := (List.pairwise_append.mp h.groups.distinct).2.2 a ha b hb
  let c := (U.length:Int)
  let d := dir A a b
  let D := dir B a b
  let F := background B a b
  have eq : Schur.diff 1 c D d = Schur.diff 1 1 (meanDelta A U a) (meanDelta A V b) := by
    funext i
    have len := h.groups.right_size.trans h.groups.left_size.symm
    simp only [D,d,dir,Schur.diff,row,Int.one_mul,meanDelta,table,
      meanPath_end A 1 h.groups.distinct (Or.inl rfl) ha,
      meanPath_end A 1 h.groups.distinct (Or.inr rfl) hb,Nat.one_mul,Int.mul_sub,len,c]
    omega
  have cor := correct F d D _ _ c (per A) _ eq
    (endpoint_pair s ha' hb' ab (.inl rfl) a ha) (endpoint_pair s ha' hb' ab (.inr rfl) b hb)
  rw [← self_dir B a b ab,← self_dir A a b ab]
  apply combine_end _ (per B) _ _ e _ _ _ _ (Int.ofNat_pos.mpr h.hp) (by omega)
    h.pr (Int.pow_pos s.pc) (h.box_mass drift ht s.pc).2 s.pb
    (Int.le_trans (Int.mul_le_mul_of_nonneg_right tl (Int.le_of_lt h.positive)) h.separation) cor
  have g := drift (.form a b a b) ⟨ha',hb',ha',hb',ab,ab⟩
  have rad : radius U V e r a b = r := by
    apply if_neg
    rintro (⟨_,m⟩|⟨m,_⟩)
    · exact (List.pairwise_append.mp h.groups.distinct).2.2 b m b hb rfl
    · exact (List.pairwise_append.mp h.groups.distinct).2.2 a ha a m rfl
  have len := two_length a b ab
  rw [List.length_finRange,show ((List.finRange n).erase a).erase b = rest a b from double_erase a b] at len
  have qeq : Q = c*c*c^(rest a b).length := by
    change c^n = _
    rw [congrArg (fun m : Nat => c^m) len,Int.pow_succ,Int.pow_succ]
    ac_rfl
  simp only [scale,value,degree,rad] at g
  have l := Int.mul_le_mul_of_nonneg_left g.1 (Int.le_of_lt (Int.mul_pos s.pc s.pc))
  have u := Int.mul_le_mul_of_nonneg_left g.2 (Int.le_of_lt (Int.mul_pos s.pc s.pc))
  rw [Int.mul_neg] at l
  rw [qeq]
  have qeq2 : (U.length:Int)^n = c*c*c^(rest a b).length := qeq
  simp only [qeq2,F,d,background_eval,c,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,bounded] at l u ⊢
  exact ⟨l,u⟩
end Minc.Path
