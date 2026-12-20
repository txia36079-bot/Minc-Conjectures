import CoordinateMass
import HallBound

namespace Minc
open Average Kernel
variable {n k q : Nat} {A : Matrix n} {u s t : Fin n} {m : Int}

private theorem weight_scalar (P m U d c g : Int)
    (hp : 0 < P) (width : 1000*m ≤ P) (hu : P-m ≤ U) (hd : d ≤ P+m)
    (hc : 0 ≤ c) (hg : 0 ≤ g) (h : P*(U*c-d*g) ≤ 20*m*(U*c)) :
    c ≤ 4*g := by
  have pos : 0 < U := by omega
  have hm := Int.mul_le_mul_of_nonneg_right (show 2*(20*m) ≤ P by omega)
    (Int.mul_nonneg (Int.le_of_lt pos) hc)
  have he : U*c ≤ 2*(d*g) := by
    apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_sub] at h
    rw [Int.mul_assoc 2] at hm
    rw [Int.mul_left_comm P 2]
    omega
  have hd' := Int.mul_le_mul_of_nonneg_right (show d ≤ 2*U by omega) hg
  apply Int.le_of_mul_le_mul_left _ pos
  rw [Int.mul_assoc 2] at hd'
  rw [Int.mul_left_comm U 4]
  omega

theorem BandTriple.weight_upper (h : BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (width : 1000*m ≤ (per A : Int)) (i : Fin n)
    (D b : Int) (hb : 0 < b ∧ b*gNum A u s t i = D) :
    b * (minor A [u] [i] : Int) ≤ 4*D := by
  have hu := h.b
  have hd := h.a
  unfold InBand at hu hd
  have tilt := (h.coordinate hm hk budget i).2
  unfold rowTilt rowCross at tilt
  rw [g_contract A u s t i h.ut.symm h.st.symm] at tilt
  have small := weight_scalar (per A) m (overlapNum A u t) (overlapNum A u s)
    (minor A [u] [i]) (gNum A u s t i) (Int.ofNat_pos.mpr (per_pos A hm.1 (by omega)))
    width (by omega) (by omega) (Int.ofNat_nonneg _)
    (Int.le_of_lt (h.g_pos hm hk budget i)) tilt
  rw [← hb.2,Int.mul_left_comm 4 b]
  exact Int.mul_le_mul_of_nonneg_left small (Int.le_of_lt hb.1)

private theorem weight_list (xs : List (Fin n)) (a : Fin n → Nat) (b : Fin n → Int)
    (c D : Int) (bound : ∀ t ∈ xs, 0 < a t → b t*c ≤ 4*D) :
    total xs (fun t => (a t : Int)*b t) * c ≤ ((xs.map a).sum : Int)*(4*D) := by
  induction xs with
  | nil => simp [total]
  | cons t xs ih =>
    change ((a t : Int)*b t + total xs (fun j => (a j : Int)*b j)) * c ≤ _
    rw [List.map_cons,List.sum_cons,Int.natCast_add,Int.add_mul,Int.add_mul,Int.mul_assoc]
    apply Int.add_le_add _ (ih (fun j hj => bound j (List.mem_cons_of_mem t hj)))
    by_cases pos : 0 < a t
    · exact Int.mul_le_mul_of_nonneg_left (bound t (by simp) pos) (Int.ofNat_nonneg _)
    simp [Nat.eq_zero_of_not_pos pos]

theorem weight_upper (i : Fin n) (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (width : 1000*m ≤ (per A : Int)) (D : Int) (hD : 0 < D) (b : Fin n → Int)
    (hb : ∀ t ∈ rest u s, 0 < b t ∧ (0 < A t i → b t*gNum A u s t i = D)) :
    total (rest u s) (fun t => (A t i : Int)*b t) * minor A [u] [i] ≤ 4*(k : Int)*D := by
  have cap : ((rest u s).map fun t => A t i).sum ≤ k := by
    rw [← hm.1.2 i]
    exact Hall.cover _ _ _ (rest_nodup u s) (fun t _ _ => Laplace.member t)
  apply Int.le_trans (weight_list _ (fun t => A t i) b _ D
    (fun t ht pos => (bands t ht pos).weight_upper hm hk budget width i D (b t)
      ⟨(hb t ht).1, (hb t ht).2 pos⟩))
  rw [Int.mul_assoc 4,Int.mul_left_comm 4]
  exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr cap) (by omega)

end Minc
