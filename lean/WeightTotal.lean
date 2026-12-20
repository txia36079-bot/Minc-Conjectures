import WeightClose
namespace Minc
open Average Kernel
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

private theorem weight_sum_error (l : List (Fin n)) (a : Fin n → Nat) (b : Fin n → Int)
    (P c D E : Int) (h : ∀ t ∈ l, 0 < a t → -E ≤ P*(b t*c-D) ∧ P*(b t*c-D) ≤ E) :
    let W := total l (fun t => (a t:Int)*b t)
    let X := ((l.map a).sum : Int);
    -(X*E) ≤ P*(W*c-X*D) ∧ P*(W*c-X*D) ≤ X*E := by
  induction l with
  | nil => simp [total]
  | cons t l ih =>
    have tail := ih (fun v hv => h v (by simp [hv]))
    have head : -((a t:Int)*E) ≤ P*((a t:Int)*b t*c-(a t:Int)*D) ∧
        P*((a t:Int)*b t*c-(a t:Int)*D) ≤ (a t:Int)*E := by
      by_cases pos : 0 < a t
      · obtain ⟨low,high⟩ := h t (by simp) pos
        have al := Int.mul_le_mul_of_nonneg_left low (Int.ofNat_nonneg (a t))
        have ah := Int.mul_le_mul_of_nonneg_left high (Int.ofNat_nonneg (a t))
        rw [Int.mul_neg] at al
        rw [Int.mul_assoc,← Int.mul_sub,Int.mul_left_comm]
        exact ⟨al,ah⟩
      simp [Nat.eq_zero_of_not_pos pos]
    simp only [total,List.map_cons,List.sum_cons,Int.natCast_add] at tail ⊢
    simp only [Int.add_mul,Int.mul_sub,Int.mul_add] at head tail ⊢
    omega

private theorem mass_error (P k m D W c X Y : Int) (hp : 0 ≤ P) (hm : 0 ≤ m) (hd : 0 < D)
    (hx : X ≤ k) (hy : k ≤ X+Y) (cap : P*Y ≤ k*m)
    (h : -(X*(200*m*D)) ≤ P*(W*c-X*D) ∧ P*(W*c-X*D) ≤ X*(200*m*D)) :
    -(201*m*k*D) ≤ P*(W*c-k*D) ∧ P*(W*c-k*D) ≤ 201*m*k*D := by
  have dn := Int.le_of_lt hd
  have hi := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hx hp) dn
  have lo := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hy hp) dn
  have cpd := Int.mul_le_mul_of_nonneg_right cap dn
  have size := Int.mul_le_mul_of_nonneg_right hx (Int.mul_nonneg hm dn)
  have kn : 0 ≤ k*(m*D) := by
    have y : 0 ≤ Y := by omega
    have nonneg := Int.mul_nonneg hp y
    rw [← Int.mul_assoc]
    exact Int.mul_nonneg (by omega) dn
  rw [Int.mul_add,Int.add_mul] at lo
  rw [Int.mul_assoc k] at cpd
  rw [Int.mul_assoc 200,Int.mul_left_comm X 200,Int.mul_sub,← Int.mul_assoc P X] at h
  rw [Int.mul_sub,← Int.mul_assoc P k,
    show 201*m*k*D = 201*(k*(m*D)) by ac_rfl]
  omega

/-- Add the errors on the column support, then account for the two
omitted rows. Their combined mass costs one extra unit in the constant. -/
theorem weight_total (i : Fin n)
    (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (nn : 0 ≤ m) (width : 1000*m ≤ (per A : Int))
    (D : Int) (hd : 0 < D) (b : Fin n → Int)
    (hb : ∀ t ∈ rest u s, 0 < b t ∧ (0 < A t i → b t*gNum A u s t i = D))
    (cap : (per A : Int)*((A u i : Int)+A s i) ≤ (k:Int)*m) :
    let W := total (rest u s) (fun t => (A t i:Int)*b t)
    let c := (minor A [u] [i] : Int);
    -(201*m*(k:Int)*D) ≤ (per A:Int)*(W*c-(k:Int)*D) ∧
      (per A:Int)*(W*c-(k:Int)*D) ≤ 201*m*(k:Int)*D := by
  intro W c
  let X := ((rest u s).map fun t => A t i).sum
  have size : X ≤ k ∧ k ≤ X + (A u i + A s i) := by
    have h := hm.1.2 i
    rw [Column.take_out _ u (Laplace.member u)] at h
    unfold X rest
    rw [← double_erase]
    by_cases hs : s ∈ (List.finRange n).erase u
    · rw [Column.take_out _ s hs] at h
      omega
    rw [List.erase_of_not_mem hs]
    omega
  exact mass_error (per A) k m D W c X ((A u i:Int)+A s i) (Int.ofNat_nonneg _) nn hd
    (by omega) (by omega) cap (weight_sum_error (rest u s) (fun t => A t i) b (per A)
      c D (200*m*D) (fun t ht pos => (bands t ht pos).weight_close hm hk budget width i
        D (b t) ⟨(hb t ht).1,(hb t ht).2 pos⟩))

end Minc
