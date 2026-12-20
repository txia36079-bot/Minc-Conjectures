import PathStage

set_option exponentiation.threshold 1000
namespace Minc.Path.Stage
open Grid Kernel
variable {n k q ℓ W N t : Nat} {A B : Matrix n} {U V : List (Fin n)}
    {e r T L c : Int} {a b i j w z : Fin n}
    (s : Stage A B U V k q ℓ W N t e r T L c)
include s

private theorem transfer (a b : Fin n) (d : Fin n → Int) (Z K : Int)
    (hk : 0 ≤ K) (hw : w ∈ U++V) (hz : z ∈ U++V)
    (h : ∀ i ∈ U++V, ∀ j ∈ U++V,
      bounded (10^73*K*radius U V e r i j) ((c*per A)*Z*H B a b (dir A i j) d)) :
    bounded K (100*(Z*H B a b (row B w) d-Z*H B a b (row B z) d)) := by
  let F := background B a b
  let G := fun x => (c*per A)*Z*F.K x d
  have zero : G (fun _ => 0) = 0 := by
    have eq : (fun _ : Fin n => (0:Int)) = Schur.diff 0 0 d d := by funext i; simp [Schur.diff]
    simp [G,eq,F.lin]
  have add (x y) : G (fun i => x i+y i) = G x + G y := by
    have eq : (fun i => x i+y i) = Schur.diff 1 (-1) x y := by
      funext i; simp [Schur.diff,Int.neg_mul]
    simp [G,eq,F.lin,Int.neg_mul,Int.mul_add]
  have p := Int.mul_nonneg (show (0:Int) ≤ 10^73 by decide) hk
  have g (i) (hi : i ∈ U++V) (j) (hj : j ∈ U++V) (_ : i ≠ j) :
      bounded (10^73*K*r) (G (dir A i j)) := by
    rw [bounded_iff]
    apply Int.le_trans ((bounded_iff _ _).mp (h i hi j hj))
    apply Int.mul_le_mul_of_nonneg_left _ p
    unfold radius
    split
    · exact s.cond.er
    · exact Int.le_refl _
  have m := mean_path_bound G zero add A U V N t s.cond.groups.distinct
    (s.cond.groups.left_size.trans s.cond.groups.right_size.symm) s.time
    _ (Int.mul_nonneg p (Int.le_of_lt s.cond.pr)) g w hw z hz
  rw [← s.table,← s.denom] at m
  unfold G dir at m
  rw [F.lin,Int.one_mul,Int.one_mul,Int.mul_assoc (c*per A),
    Int.mul_sub Z,Int.mul_assoc c (per A:Int),bounded_scaled_iff _ _ _ (Int.le_of_lt s.pc)] at m
  have m' := Int.le_of_mul_le_mul_left m s.pc
  rw [Int.natAbs_mul,Int.natCast_mul,Int.natAbs_of_nonneg (Int.ofNat_nonneg (per A))] at m'
  have cap := Int.le_trans (Int.mul_le_mul_of_nonneg_right
    (show 100*10^73 ≤ (W:Int) by have := s.width; omega) (Int.le_of_lt s.cond.pr)) s.cond.width
  have v := Int.mul_le_mul_of_nonneg_left m' (show (0:Int) ≤ 100 by decide)
  rw [Int.mul_left_comm 100 (per A:Int),show 100*(10^73*K*r) = 100*10^73*r*K by ac_rfl] at v
  rw [bounded_scaled_iff _ _ _ (by decide)]
  exact Int.le_of_mul_le_mul_left (Int.le_trans v (Int.mul_le_mul_of_nonneg_right cap hk))
    (Int.ofNat_pos.mpr s.cond.hp)

theorem row_test (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (hw : w ∈ U++V) (hi : i ∈ U++V) (hj : j ∈ U++V) :
    bounded (10^73*(per B:Int)*radius U V e r i j)
      (c*per A*H B a b (row B w) (dir A i j)) := by
  let K := (per B:Int)*radius U V e r i j
  have pk : 0 ≤ K := Int.le_of_lt (Int.mul_pos s.pb (s.pr i j))
  have v := s.transfer a b (dir A i j) (c*per A) K pk hw ha (by
    intro u hu v hv
    rw [bounded_iff]
    apply Int.le_trans ((bounded_iff _ _).mp (s.pair ha hb ab hu hv hi hj))
    rw [show 10^71*(per B:Int)*radius U V e r u v*radius U V e r i j =
      10^71*(K*radius U V e r u v) by unfold K; ac_rfl,Int.mul_assoc (10^73)]
    exact Int.mul_le_mul_of_nonneg_right (by decide) (Int.mul_nonneg pk (Int.le_of_lt (s.pr u v))))
  have q := s.cond.grad_bound s.drift s.precision s.pc hb hi hj
  rw [← h_gradient B b a ab.symm,flip_H B b a,Int.mul_assoc (10^35)] at q
  rw [Int.mul_assoc (10^73)]
  unfold bounded at q v ⊢
  unfold K at *
  omega

theorem row_close (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (hw : w ∈ U++V) (hz : z ∈ U++V) :
    bounded (per B:Int) (10*(H B a b (row B w) (row B z)-per B)) := by
  have f (x) (hx : x ∈ U++V) (i) (hi : i ∈ U++V) (j) (hj : j ∈ U++V) :
      bounded (10^73*(per B:Int)*radius U V e r i j)
        (c*per A*1*H B a b (dir A i j) (row B x)) := by
    rw [Int.mul_one,show H B a b (dir A i j) (row B x) = H B a b (row B x) (dir A i j)
      from Hessian.form_symm B _ _ _ _]
    exact s.row_test ha hb ab hx hi hj
  have x := s.transfer a b (row B z) 1 (per B) (Int.le_of_lt s.pb) hw ha (f z hz)
  have y := s.transfer a b (row B a) 1 (per B) (Int.le_of_lt s.pb) hz hb (f a ha)
  rw [background_su B a b ab,show H B a b (row B z) (row B a) = H B a b (row B a) (row B z)
    from Hessian.form_symm B _ _ _ _] at y
  simp only [bounded,Int.one_mul] at x y ⊢
  omega

theorem row_pair (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (hw : w ∈ U++V) (hz : z ∈ U++V) :
    (per B:Int) ≤ 2*H B a b (row B w) (row B z) ∧
      H B a b (row B w) (row B z) ≤ 2*(per B:Int) := by
  have h := s.row_close ha hb ab hw hz
  unfold bounded at h
  omega
end Minc.Path.Stage
