import SliceBound
import Pivot
import Unscale
import ThreeList

namespace Minc.Hessian
open Graph
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

def OneDirection : Prop :=
  ∃ a : Fin n → Int, ∀ x, form A rs cs x a = 0 → form A rs cs x x ≤ 0

theorem OneDirection.reverse (h : OneDirection A rs cs) (b x : Fin n → Int)
    (hb : 0 < form A rs cs b b) :
    form A rs cs b b * form A rs cs x x ≤ form A rs cs b x * form A rs cs b x := by
  obtain ⟨a,ha⟩ := h
  rw [Int.mul_comm (form A rs cs b b)]
  exact Schur.reverse_cauchy (asForm A rs cs) a b ha hb x

theorem one_positive (hc : cs.Nodup) (hlen : cs.length = rs.length + 2)
    (ha : ∀ r ∈ rs, ∀ c ∈ cs, 0 < A r c) : OneDirection A rs cs := by
  induction rs generalizing cs with
  | nil =>
    obtain _ | ⟨i, _ | ⟨j, _ | ⟨l,cs⟩⟩⟩ := cs <;> simp at hlen
    refine ⟨fun t => if t = i then 1 else 0, ?_⟩
    intro x hx
    have e : i ≠ j := by simpa using hc
    simp [form, weight, expand, e, Ne.symm e] at hx ⊢
    simp [hx]
  | cons r rs ih =>
    let a := fun j => (A r j : Int)
    have pa : ∀ i ∈ cs, 0 < a i := fun i hi => Int.ofNat_pos.mpr (ha r (by simp) i hi)
    have deg := scaled_degree A rs cs r hc hlen ha
    have small (i : Fin n) (hi : i ∈ cs) (z : Fin n → Int) :
        form A rs (cs.erase i) a a * form A rs (cs.erase i) z z ≤
        form A rs (cs.erase i) a z * form A rs (cs.erase i) a z := by
      have sub := ih (cs.erase i) (hc.erase i)
        (by rw [List.length_erase_of_mem hi,hlen]; simp)
        (fun t ht c h => ha t (by simp [ht]) c (List.mem_of_mem_erase h))
      apply OneDirection.reverse _ _ _ sub
      have h := deg i hi
      rw [degree_form A rs cs r hc i] at h
      apply Int.lt_of_mul_lt_mul_left _ (Int.ofNat_nonneg (A r i))
      rw [Int.mul_zero]
      exact h
    refine ⟨a, ?_⟩
    intro x hx
    obtain ⟨c,hc',z,hz⟩ := clear_scale cs a x hc pa
    have ortho : sum cs (fun i => degree cs (scaled A rs cs r) i * z i) = 0 := by
      rw [scaled_zero, factor_form A _ cs _ _ x a c 1 hz (fun j _ => (Int.one_mul _).symm),
        hx, Int.mul_zero]
    have h := transfer cs (scaled A rs cs r) (slice A rs cs r) hc
      (scaled_symm A rs cs r) (scaled_nonneg A rs cs r) (scaled_pos A rs cs r hlen ha)
      deg (decomp A rs cs r hc) (slice_bound A rs cs r hc small) z ortho
    rw [scaled_form, factor_form A _ cs _ _ x x c c hz hz] at h
    apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hc' hc')
    rw [Int.mul_zero]
    exact h
end Minc.Hessian
