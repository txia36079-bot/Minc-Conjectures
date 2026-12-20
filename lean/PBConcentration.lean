import PBRepresentation
import PBAdjacent
import PBMGF
import PBThreshold
import PBVariance
import PBTilt
import BinaryReduction

namespace Minc.PB
open Stable

theorem binary_of_representation (h : Representation) : BinaryDrop := by
  intro R hr
  refine ⟨threshold R, threshold_large R, ?_⟩
  intro ℓ F d hl sign hd width bx by' gap size
  unfold Grid.bounded at bx by'
  have hf : 0 < F ℓ := by omega
  have hm : 0 < F (ℓ-1) := by omega
  have hn : 0 < F (ℓ+1) := by omega
  let P := (F ℓ : ℝ)
  have hp : 0 < P := Nat.cast_pos.mpr hf
  have pd : (0:ℝ) < d := by exact_mod_cast hd
  have small : 100*(d:ℝ) ≤ P := by unfold P; exact_mod_cast width
  have lx : |(F (ℓ+1):ℝ)-P| ≤ d := by rw [abs_le]; unfold P; exact_mod_cast bx
  have ly : |(F (ℓ-1):ℝ)-P| ≤ d := by rw [abs_le]; unfold P; exact_mod_cast by'
  have g : (d:ℝ)^2 ≤ R*(P^2-(F (ℓ+1):ℝ)*F (ℓ-1)) := by
    unfold P
    rw [pow_two,pow_two,mul_comm (F (ℓ+1):ℝ)]
    exact_mod_cast gap
  have sz : (threshold R:ℝ)*P^2 ≤ (ℓ:ℝ)*(d:ℝ)^2 := by
    unfold P
    rw [pow_two,pow_two,←mul_assoc,←mul_assoc]
    exact_mod_cast size
  have fl : P^2 ≤ (ℓ:ℝ)*(d:ℝ)^2 := by
    have u : (1:ℝ) ≤ threshold R := by
      exact_mod_cast (show 1 ≤ threshold R from le_trans (by decide) (threshold_large R))
    exact le_trans (le_mul_of_one_le_left (sq_nonneg _) u) sz
  let x := ((2*ℓ).choose (ℓ+1):ℝ)*F (ℓ+1) / (((2*ℓ).choose ℓ:ℝ)*F ℓ)
  obtain ⟨lo,hi,dev,curv⟩ := tilt R ℓ P d (F (ℓ+1)) (F (ℓ-1)) hr hl hp pd
    (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm) small lx ly g fl
  have px : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) lo
  obtain ⟨ps,Z,v,hz,coeff,ev⟩ := h (2*ℓ) F sign ⟨ℓ,by omega,hf⟩ x px
  obtain ⟨prev,peak,eq,ratio⟩ := adjacent hl hf hm px hz coeff rfl
  obtain ⟨_,_,bound,mass⟩ := variance_peak v ℓ prev peak eq
  have hv := variance_nonneg v
  have budget : ((d:ℝ)/P)^2*variance ps ≤ 2*R := by
    refine le_trans (mul_le_mul_of_nonneg_right curv hv) ?_
    rw [mul_assoc,mul_comm (2:ℝ)]
    rw [ratio] at bound
    exact mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg R)
  let A : ℝ := 4^(2*(1+16*R)+2)
  have mg : (ps.map (fun p => 1-p+p*x)).prod ≤ x^ℓ*A :=
    mgf ps ℓ v peak eq prev x lo hi (1+16*R) (variance_budget R P d _ x hv dev budget)
  have b := threshold_bound R ℓ P d _ A _ hp pd peak (by unfold A; positivity) hv
    (by linarith) budget mass le_rfl sz
  let C : ℝ := (2*ℓ).choose ℓ
  have pc : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have res : 4*((binary (2*ℓ) F (GI.real 1) (GI.real 1)).re:ℝ) < P*2^(2*ℓ) := by
    rw [ev]
    apply lt_of_mul_lt_mul_left _ pc.le
    calc
      _ ≤ C*(4*(Z*(x^ℓ*A))) := by gcongr
      _ = Z*x^ℓ*(4*C*A) := by ring
      _ < Z*x^ℓ*(2^(2*ℓ)*law ps ℓ) := mul_lt_mul_of_pos_left b (by positivity)
      _ = Z*x^ℓ*law ps ℓ*2^(2*ℓ) := by ring
      _ = C*(P*2^(2*ℓ)) := by rw [←coeff, mul_assoc]
  unfold P at res
  exact_mod_cast res

theorem of_representation (h : Representation) : SparseDescent ∧ LargeDegree :=
  Minc.of_binary (binary_of_representation h)
end Minc.PB
#print axioms Minc.PB.of_representation
