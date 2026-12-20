import PBConditional
import PBMoment
import PBPeak

namespace Minc.PB

theorem variance_nonneg {ps : List ℝ} (h : valid ps) : 0 ≤ variance ps := by
  unfold variance
  rw [← Fin.sum_univ_fun_getElem]
  apply Finset.sum_nonneg
  intro i _
  have p := h ps[i.val] (List.getElem_mem _)
  exact mul_nonneg p.1 (sub_nonneg.mpr p.2)

theorem variance_peak {ps : List ℝ} (h : valid ps) (k : ℕ)
    (hp : 0 < law ps ((k:ℤ)-1)) (hk : 0 < law ps k)
    (eq : law ps ((k:ℤ)+1) = law ps k) :
    (k:ℝ) ≤ mean ps ∧ mean ps ≤ (k:ℝ)+1 ∧
    (1-law ps ((k:ℤ)-1)/law ps k)*variance ps ≤ 2 ∧
    1 ≤ 1000*(variance ps+1)*(law ps k)^2 := by
  have hn : 0 < law ps ((k:ℤ)+1) := by rw [eq]; exact hk
  have cc := conditional_curvature h k hp hk eq
  have sm : ∑ i : Fin ps.length, ps[i] = mean ps := Fin.sum_univ_getElem ps
  have sv : ∑ i : Fin ps.length, ps[i]*(1-ps[i]) = variance ps :=
    Fin.sum_univ_fun_getElem ps (fun x => x*(1-x))
  have lo := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (cc i).1)
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (cc i).2.1)
  have cv := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (cc i).2.2)
  rw [sm,sum_cond ps _ hk] at lo
  rw [sm,sum_cond ps _ hn] at hi
  rw [← Finset.mul_sum,sv,Finset.sum_sub_distrib,sum_cond ps _ hn,sum_cond ps _ hp] at cv
  push_cast at lo hi cv
  refine ⟨lo,hi,by linarith,?_⟩
  apply peak (fun j => law ps j) (ps.length+1) k (variance ps+1)
    (fun j => nonneg h j) (fun j => mode h k eq hk j) (law_mass ps)
  · rw [law_moment]
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  · exact le_add_of_nonneg_left (variance_nonneg h)

end Minc.PB
