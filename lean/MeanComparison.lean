import MeanEnergy
import AverageMean

namespace Minc
open Kernel Average
variable {n k q : Nat} {A : Matrix n} {u s : Fin n} {m : Int}

theorem mean_comparison (i : Fin n) (bands : ∀ t ∈ rest u s, 0 < A t i → BandTriple A k m u s t)
    (hm : LocalMinimum A k q) (hk : 2 ≤ k) (budget : q*3 ≤ k)
    (width : 1000*m ≤ (per A : Int)) (gap : A u i + A s i < k) :
    ∃ D : Int, 0 < D ∧ ∃ b : Fin n → Int,
      (∀ t ∈ rest u s, 0 < b t ∧ (0 < A t i → b t*gNum A u s t i = D)) ∧
      let W := total (rest u s) (fun t => (A t i:Int)*b t)
      0 < W ∧ ∀ z : Fin n → Int, H A u s (unitZ i) z = 0 →
        let P := (per A : Int)
        let C := 440*440*8000*m*m
        let X := z i*(D*W) - H A u s (meanNumerator A u s i b) z
        (2*(P*P*X))*(2*(P*P*X)) ≤ C*C*W*W*W*D*(-H A u s z z) := by
  obtain ⟨D,hd,b,hb,h⟩ := band_average i bands hm hk budget width
  refine ⟨D,hd,b,hb,weight_mass_pos hm.1 i b (fun t ht => (hb t ht).1) gap,?_⟩
  intro z hz P C X
  have e := h z (by rw [← h_unit]; exact hz)
  dsimp only at e
  have eq := fun t ht => (hb t ht).2
  rw [average_mean,weighted_kernel A u s i b D eq _ z hz,mean_value A u s i b D eq,
    mean_energy A u s i b D eq z hz] at e
  exact mean_cancel P D _ C X _ hd e
end Minc
