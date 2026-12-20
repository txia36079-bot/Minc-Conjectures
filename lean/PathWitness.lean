import GroupRows

namespace Minc

theorem path_witness {ι : Type} [DecidableEq ι] (W : List ι) (nd : W.Nodup)
    (size : 3 ≤ W.length) (a b : ι) : ∃ j ∈ W, j ≠ a ∧ j ≠ b := by
  have len : 0 < ((W.erase a).erase b).length := by
    by_cases ha : a ∈ W
    · by_cases hb : b ∈ W.erase a
      · rw [List.length_erase_of_mem hb,List.length_erase_of_mem ha]; omega
      rw [List.erase_of_not_mem hb,List.length_erase_of_mem ha]; omega
    rw [List.erase_of_not_mem ha]
    by_cases hb : b ∈ W
    · rw [List.length_erase_of_mem hb]; omega
    rw [List.erase_of_not_mem hb]; omega
  obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos len
  have hj' := List.mem_of_mem_erase hj
  refine ⟨j,List.mem_of_mem_erase hj',?_,?_⟩
  · intro h; subst j; exact nd.not_mem_erase hj'
  · intro h; subst j; exact (nd.erase a).not_mem_erase hj

theorem path_size (M P r : Int) (ℓ : Nat) (large : 10^6 ≤ M)
    (floor : M*P*P ≤ (ℓ:Int)*r*r) (width : 1000*r ≤ P)
    (hp : 0 < P) (hr : 0 < r) : 3 ≤ ℓ := by
  have pp := Int.mul_pos hp hp
  have h := Int.mul_le_mul (show r ≤ P by omega) (show r ≤ P by omega)
    (Int.le_of_lt hr) (Int.le_of_lt hp)
  rw [Int.mul_assoc,Int.mul_assoc (ℓ:Int)] at floor
  have low := Int.mul_le_mul_of_nonneg_right large (Int.le_of_lt pp)
  apply Nat.le_of_not_gt
  intro bad
  have up := Int.mul_le_mul_of_nonneg_right (show (ℓ:Int) ≤ 2 by omega)
    (Int.le_of_lt (Int.mul_pos hr hr))
  omega

theorem path_other {ι : Type} [DecidableEq ι] (U V : List ι) (nd : (U++V).Nodup)
    (size : 3 ≤ U.length) (a : ι) (_ha : a ∈ U++V) : ∃ b ∈ U++V, b ≠ a := by
  obtain ⟨b,hb,ne,_⟩ := path_witness (U++V) nd (by rw [List.length_append]; omega) a a
  exact ⟨b,hb,ne⟩

end Minc
