import PathReduction
import FallingHalf
import PathBox

namespace Minc.Path
variable {n k q ℓ W : Nat} {A B : Matrix n} {U V X : List (Fin n)} {e r T L : Int}

private theorem append_sum (l m : List Nat) : (l++m).sum = l.sum + m.sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,Nat.add_assoc]

private theorem const_sum (l : List (Fin n)) (f : Fin n → Nat) (x : Nat)
    (h : ∀ i ∈ l, f i = x) : (l.map f).sum = l.length*x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,h i (by simp),ih (fun j hj => h j (by simp [hj])),
      List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

variable (h : Conditions A U V k q ℓ W e r L) (table : B = meanPath A U V 1 1)
include h table

theorem Conditions.end_entry (side : X = U ∨ X = V) {i : Fin n} (hi : i ∈ X) (j : Fin n) :
    B i j = (X.map fun a => A a j).sum := by
  rw [table,meanPath_end A 1 h.groups.distinct side hi,Nat.one_mul]

theorem Conditions.end_rows (side : X = U ∨ X = V) {i j : Fin n}
    (hi : i ∈ X) (hj : j ∈ X) : B i = B j := by
  funext l
  rw [h.end_entry table side hi,h.end_entry table side hj]

theorem Conditions.pooled_end (i j : Fin n) :
    pooledMatrix B (U++V) i j = U.length*pooledMatrix A (U++V) i j := by
  unfold pooledMatrix
  split
  · rw [List.map_append,append_sum,List.map_append,append_sum,
      const_sum U _ _ (fun a ha => h.end_entry table (.inl rfl) ha j),
      const_sum V _ _ (fun a ha => h.end_entry table (.inr rfl) ha j),
      h.groups.left_size,h.groups.right_size,Nat.mul_add]
  · rename_i out
    simp only [List.mem_append,not_or] at out
    rw [table,meanPath_outside A 1 1 out.1 out.2,Nat.one_mul]

theorem Conditions.pooled_drop (ht : 1000 ≤ T) (drift : Drift A B U V e r T U.length)
    (cap : 4*ℓ ≤ k)
    (drop : 4*per (pooledMatrix B (U++V)) < per B * (U++V).length^(U++V).length) :
    ImprovesMean A k (U++V) := by
  have l := h.groups.left_size
  have g := h.groups.right_size
  have p := h.size
  have len : (U++V).length = U.length + V.length := List.length_append
  have pos : 0 < U.length := by omega
  have bound := (h.box_mass drift ht (Int.ofNat_pos.mpr pos)).2
  rw [← Int.natCast_pow, ← Int.natCast_mul] at bound
  have le : per B ≤ 2*(per A*U.length^n) := by omega
  have eq : per (pooledMatrix B (U++V)) = U.length^n * per (pooledMatrix A (U++V)) := by
    unfold per
    rw [expand_scale _ _ _ (h.pooled_end table),List.length_finRange]
  rw [eq] at drop
  have upper := Nat.lt_of_lt_of_le drop (Nat.mul_le_mul_right _ le)
  apply improves_mean_half h.groups.distinct (by omega) (by omega) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := 2*U.length^n)
  simpa only [show (4:Nat)=2*2 by decide,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using upper

end Minc.Path
