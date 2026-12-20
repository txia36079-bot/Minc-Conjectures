import PathBox

namespace Minc.Path
open Grid Kernel
variable {n k q ℓ W : Nat} {A B : Matrix n} {U V : List (Fin n)}
  {e r T L c : Int}

private theorem rescale (P Q R c z : Int) (m j : Nat) (hp : 0 < P) (hr : 0 < R)
    (hc : 0 < c) (mass : P*c^(m+j) ≤ 2*Q)
    (box : bounded (10^34*R*c^m) z) :
    bounded (10^35*Q*R) (c^j*P*z) := by
  have p := Int.le_of_lt (Int.mul_pos (Int.pow_pos (m:=j) hc) hp)
  have a := Int.mul_le_mul_of_nonneg_left box.1 p
  have b := Int.mul_le_mul_of_nonneg_left box.2 p
  have u := Int.mul_le_mul_of_nonneg_right mass (Int.le_of_lt hr)
  have add (t : Nat) : c^(m+t) = c^m*c^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ,Int.mul_assoc]
  rw [add,Int.mul_assoc 2] at u
  have eq : c^j*P*(10^34*R*c^m) = 10^34*(P*(c^m*c^j)*R) := by ac_rfl
  rw [Int.mul_neg,eq] at a
  rw [eq] at b
  rw [Int.mul_assoc (10^35)]
  unfold bounded
  omega

private theorem same (A : Matrix n) (u : Fin n) :
    dir A u u = (fun _ => 0) := by funext i; simp [dir,Schur.diff]

theorem Conditions.grad_bound (h : Conditions A U V k q ℓ W e r L)
    (drift : Drift A B U V e r T c) (ht : 1000 ≤ T) (hc : 0 < c)
    {a u v : Fin n} (ha : a ∈ U++V) (hu : u ∈ U++V) (hv : v ∈ U++V) :
    bounded (10^35*(per B:Int)*radius U V e r u v)
      (c*(per A:Int)*gradient B a (dir A u v)) := by
  have pr : 0 < radius U V e r u v := by unfold radius; split; exact h.positive; exact h.pr
  by_cases eq : u = v
  · subst v
    have p := Int.mul_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10^35 by decide)
      (Int.ofNat_nonneg (per B))) (Int.le_of_lt pr)
    have z : gradient B a (fun _ => 0) = 0 := by
      unfold gradient
      generalize List.finRange n = xs
      induction xs <;> simp_all
    rw [same,z,Int.mul_zero]
    unfold bounded; omega
  have mass := (h.box_mass drift ht hc).1
  have len : ((List.finRange n).erase a).length + 1 = n := by
    rw [List.length_erase_of_mem (Laplace.member a),List.length_finRange]
    omega
  rw [← congrArg (fun m : Nat => c^m) len] at mass
  have g := rescale _ _ _ _ _ _ _ (Int.ofNat_pos.mpr h.hp) pr hc mass
    (h.box drift ht hc (.grad a u v) ⟨ha,hu,hv,eq⟩)
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using g

theorem Conditions.form_bound (h : Conditions A U V k q ℓ W e r L)
    (drift : Drift A B U V e r T c) (ht : 1000 ≤ T) (hc : 0 < c)
    {a b u v : Fin n} (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (hu : u ∈ U++V) (hv : v ∈ U++V) :
    bounded (10^35*(per B:Int)*radius U V e r u v*radius U V e r u v)
      ((c*(per A:Int))*(c*(per A:Int))*H B a b (dir A u v) (dir A u v)) := by
  have pr : 0 < radius U V e r u v := by unfold radius; split; exact h.positive; exact h.pr
  by_cases eq : u = v
  · subst v
    have p := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (show (0:Int) ≤ 10^35 by decide)
      (Int.ofNat_nonneg (per B))) (Int.le_of_lt pr)) (Int.le_of_lt pr)
    have z := (background B a b).lin 1 1 (row A u) (row A u) (dir A u u)
    rw [Int.sub_self] at z
    change H B a b (dir A u u) (dir A u u) = 0 at z
    rw [z,Int.mul_zero]
    unfold bounded; omega
  have mass := (h.box_mass drift ht hc).1
  have len : (rest a b).length + 2 = n := by
    have hh := two_length a b ab
    rw [List.length_finRange,double_erase] at hh
    exact hh.symm
  rw [← congrArg (fun m : Nat => c^m) len] at mass
  have g := rescale _ _ _ _ _ _ _ (Int.ofNat_pos.mpr h.hp) (Int.mul_pos pr pr) hc mass
    (h.box drift ht hc (.form a b u v) ⟨ha,hb,hu,hv,ab,eq⟩)
  simp only [value,Int.pow_succ,Int.pow_zero,Int.one_mul] at g
  rw [Int.mul_assoc (10^35*(per B:Int))]
  refine Eq.mpr (congrArg (bounded _) ?_) g
  ac_rfl

end Minc.Path
