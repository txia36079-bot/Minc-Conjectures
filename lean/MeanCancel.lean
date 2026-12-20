import Average

namespace Minc
open Average
variable {ι : Type} [DecidableEq ι]

private theorem cancel_aux (l holes : List ι) (nd : l.Nodup)
    (F G : ι → Int) (P E B : Int) (he : 0 ≤ E) (hb : 0 ≤ B)
    (out : ∀ i ∈ l, i ∉ holes → -E ≤ P*F i-G i ∧ P*F i-G i ≤ E)
    (inside : ∀ i ∈ l, i ∈ holes → -B ≤ G i ∧ G i ≤ B) :
    let X := P*total (l.filter (fun i => decide (i ∉ holes))) F - total l G
    let M := (l.length:Int)*E+(holes.length:Int)*B;
    -M ≤ X ∧ X ≤ M := by
  induction l generalizing holes with
  | nil =>
    have := Int.mul_nonneg (Int.ofNat_nonneg holes.length) hb
    simp [total]; omega
  | cons i l ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    by_cases hi : i ∈ holes
    · have h := inside i (by simp) hi
      have ne (j) (hj : j ∈ l) : j ≠ i := by intro e; subst j; contradiction
      have m (j) (hj : j ∈ l) : j ∈ holes.erase i ↔ j ∈ holes :=
        List.mem_erase_of_ne (ne j hj)
      have a := ih (holes.erase i) nd
        (fun j hj hn => out j (by simp [hj]) (mt (m j hj).mpr hn))
        (fun j hj hn => inside j (by simp [hj]) ((m j hj).mp hn))
      have eq : l.filter (fun j => decide (j ∉ holes.erase i)) =
          l.filter (fun j => decide (j ∉ holes)) := by
        apply List.filter_congr
        intro j hj
        simp [m j hj]
      dsimp only at a
      rw [eq] at a
      have len : holes.length = (holes.erase i).length + 1 := by
        have := List.length_erase_of_mem hi
        have : 0 < holes.length := List.length_pos_of_mem hi
        omega
      dsimp only
      rw [List.filter_cons_of_neg (p := fun j => decide (j ∉ holes)) (a := i) (by simp [hi])]
      simp only [total,List.filter_cons_of_neg (show ¬ decide (i ∉ holes) = true by simp [hi]), List.map_cons,List.sum_cons,len,List.length_cons,Int.natCast_add, Int.natCast_one,Int.add_mul,Int.one_mul] at a ⊢
      omega
    · have h := out i (by simp) hi
      have a := ih holes nd (fun j hj => out j (by simp [hj]))
        (fun j hj => inside j (by simp [hj]))
      simp [total, hi, Int.add_mul,Int.mul_add] at a ⊢
      omega

theorem mean_cancel_scaled (l holes : List ι) (nd : l.Nodup)
    (F G : ι → Int) (P E B : Int) (_hp : 0 < P) (he : 0 ≤ E) (hb : 0 ≤ B)
    (zero : total l G = 0)
    (out : ∀ i ∈ l, i ∉ holes → -E ≤ P*F i-G i ∧ P*F i-G i ≤ E)
    (inside : ∀ i ∈ l, i ∈ holes → -B ≤ G i ∧ G i ≤ B) :
    let X := P*total (l.filter (fun i => decide (i ∉ holes))) F
    let M := (l.length:Int)*E+(holes.length:Int)*B;
    -M ≤ X ∧ X ≤ M := by
  simpa only [zero,Int.sub_zero] using cancel_aux l holes nd F G P E B he hb out inside

theorem mean_cancel (l holes : List ι) (nd : l.Nodup)
    (F G : ι → Int) (E B : Int) (he : 0 ≤ E) (hb : 0 ≤ B)
    (zero : total l G = 0)
    (out : ∀ i ∈ l, i ∉ holes → -E ≤ F i-G i ∧ F i-G i ≤ E)
    (inside : ∀ i ∈ l, i ∈ holes → -B ≤ G i ∧ G i ≤ B) :
    let X := total (l.filter (fun i => decide (i ∉ holes))) F
    let M := (l.length:Int)*E+(holes.length:Int)*B;
    -M ≤ X ∧ X ≤ M := by
  simpa only [Int.one_mul] using mean_cancel_scaled l holes nd F G 1 E B (by decide)
    he hb zero (by simpa only [Int.one_mul] using out) inside

end Minc
