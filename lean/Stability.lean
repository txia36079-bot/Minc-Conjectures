import Affine
import Homogeneous
import Cross
import Upper
namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

private theorem shifted_identity (F D z : GI) (e : Nat) :
    GI.real (D.norm^(e+1))*F + (z-F*D.conj-z)*(GI.real (D.norm^e)*D) = 0 := by
  have diff (x y : GI) : x-y-x = 0-y := by
    apply GI.ext <;> simp only [GI.sub_re,GI.sub_im,GI.zero_re,GI.zero_im] <;> omega
  rw [diff,GI.sub_mul,GI.zero_mul,Int.pow_succ,GI.real_mul]
  have eq : F * D.conj * (GI.real (D.norm^e)*D) = GI.real (D.norm^e) * GI.real D.norm * F := by
    rw [GI.mul_left_comm, GI.mul_assoc F, GI.mul_comm D.conj,
      GI.mul_conj, GI.mul_comm F, GI.mul_assoc]
  rw [eq, GI.add_comm, GI.sub_add_cancel]

theorem shifted_root (z : Fin n → GI) (j : Fin n) (hc : cs.Nodup) (hj : j ∈ cs)
    (hl : rs.length < cs.length) :
    poly A (shifted z j (poly A z rs cs) (poly A z rs (cs.erase j))) rs cs = 0 := by
  let F := poly A z rs cs
  let D := poly A z rs (cs.erase j)
  let w := fun i => GI.real D.norm * z i
  have e : ∀ i, i ≠ j → shifted z j F D i = w i := by
    intro i ne; simp [shifted,w,ne]
  rw [poly_update A w _ rs cs j hc hj e]
  have he : rs.length ≤ (cs.erase j).length := by rw [List.length_erase_of_mem hj]; omega
  have hd : cs.length-rs.length = (cs.erase j).length-rs.length+1 := by
    rw [List.length_erase_of_mem hj]; omega
  unfold w
  rw [poly_scale A z rs cs D.norm (by omega),poly_scale A z rs (cs.erase j) D.norm he,hd]
  simp only [shifted,if_true]
  exact shifted_identity F D _ _

theorem coordinate_sign (stable : StableOn A rs cs) (hc : cs.Nodup)
    (hl : rs.length < cs.length) (z : Fin n → GI) (hz : Upper cs z)
    (j : Fin n) (hj : j ∈ cs) (hd : poly A z rs (cs.erase j) ≠ 0) :
    GI.cross (poly A z rs (cs.erase j)) (poly A z rs cs) < 0 := by
  rw [GI.cross_swap]
  apply Int.lt_of_not_ge
  intro bad
  have norm := GI.norm_pos _ hd
  have tiny := Int.mul_pos norm (hz j hj)
  have hu := shifted_upper cs z j (poly A z rs cs) (poly A z rs (cs.erase j))
    hz norm (by omega)
  have hzero := stable _ hu (shifted_root A rs cs z j hc hj hl)
  let y := fun i => if i = j then (1:GI) + z j else z i
  have he : ∀ i, i ≠ j → y i = z i := by intro i e; simp [y,e]
  have h := poly_update A z y rs cs j hc hj he
  rw [hzero y,hzero z,GI.zero_add,show y j = 1+z j by simp [y],
    GI.add_sub_cancel, GI.one_mul] at h
  exact hd h.symm

private theorem sum_null (l : List (Fin n)) (f : Fin n → GI)
    (h : ∀ i ∈ l, f i = 0) : GI.sum l f = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change f i + GI.sum l f = 0
    rw [h i (by simp),GI.zero_add,ih (fun j hj => h j (by simp [hj]))]

theorem signed_term (stable : StableOn A rs cs) (hc : cs.Nodup)
    (hl : rs.length < cs.length) (z : Fin n → GI) (hz : Upper cs z)
    (r j : Fin n) (hj : j ∈ cs) :
    let D := poly A z rs (cs.erase j)
    let c := GI.cross (GI.real (A r j) * D) (poly A z rs cs)
    c ≤ 0 ∧ (c = 0 → A r j = 0 ∨ D = 0) := by
  dsimp only
  by_cases h : A r j = 0
  · simp [h,GI.cross_zero_left]
  by_cases d : poly A z rs (cs.erase j) = 0
  · simp [d,GI.cross_zero_left]
  rw [GI.cross_real_mul]
  have neg := coordinate_sign A rs cs stable hc hl z hz j hj d
  have v := Int.mul_neg_of_pos_of_neg (Int.ofNat_pos.mpr (Nat.pos_of_ne_zero h)) neg
  exact ⟨Int.le_of_lt v,fun e => False.elim ((Int.ne_of_lt v) e)⟩

/-- The upper-half-plane zero dichotomy on Gaussian integer inputs.
The background matrix may have zero entries. -/
theorem stable_on (hc : cs.Nodup) (hlen : rs.length ≤ cs.length) :
    StableOn A rs cs := by
  induction rs generalizing cs with
  | nil =>
    intro z hz h
    exact False.elim (poly_base_ne A z cs hz h)
  | cons r rs ih =>
    intro z hz h w
    have hl : rs.length < cs.length := hlen
    have sg := signed_term A rs cs (ih cs hc (by omega)) hc hl z hz r
    let f := fun j => GI.real (A r j) * poly A z rs (cs.erase j)
    have little : ∀ j ∈ cs, GI.cross (f j) (poly A z rs cs) ≤ 0 :=
      fun j hj => (sg j hj).1
    have zero : GI.sum cs f = 0 := h
    have each := GI.cross_sum_eq_zero cs f (poly A z rs cs) little
      (by rw [zero,GI.cross_zero_left])
    rw [poly]
    apply sum_null
    intro j hj
    rcases (sg j hj).2 (each j hj) with e|e
    · simp [e]
    · have he := ih (cs.erase j) (hc.erase j)
        (by rw [List.length_erase_of_mem hj]; omega) z
        (fun i hi => hz i (List.mem_of_mem_erase hi)) e w
      rw [he,GI.mul_zero]

theorem direction_nonpos (hc : cs.Nodup) (hl : rs.length < cs.length)
    (z : Fin n → GI) (hz : Upper cs z) (r : Fin n) :
    GI.cross (poly A z (r::rs) cs) (poly A z rs cs) ≤ 0 := by
  rw [poly]
  apply GI.cross_sum_nonpos
  exact fun j hj => (signed_term A rs cs (stable_on A rs cs hc (by omega))
    hc hl z hz r j hj).1
end Minc.Stable
