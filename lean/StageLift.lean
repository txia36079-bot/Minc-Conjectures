import StageReplace
import StageContract
import StageTri
namespace Minc.Path.Stage
open Grid Kernel Stable
set_option maxRecDepth 4096
set_option exponentiation.threshold 1000
variable {n k q ℓ W N t : Nat} {A B : Matrix n} {U V : List (Fin n)}
    {e r T L c : Int} {a b j l i g u v : Fin n}
    (s : Stage A B U V k q ℓ W N t e r T L c)

private theorem combine (M D x y : Int)
    (old : bounded (10^73*M) (D*y))
    (diff : bounded M (10*(D*x-D*y))) :
    bounded (10^75*M) (D*x) := by
  unfold bounded at *
  omega

include s
private theorem lift_diff (a b : Fin n) (hl : l ∈ U++V) (hj : j ∈ U++V)
    (x y : Fin n → Int) (D M : Int) (pm : 0 ≤ M)
    (h : ∀ i ∈ U++V, ∀ g ∈ U++V,
      bounded (10^240*M*radius U V e r i g)
        (c*per A*(D*third B a b j (dir A i g) x y))) :
    bounded M (10*(D*third B a b j (row B l) x y - D*third B a b j (row B j) x y)) := by
  exact s.replace hl hj (fun z => D*third B a b j z x y)
    (by intro z w; simp only [third,tri_add,Int.mul_add]) M pm (fun i hi g hg _ => h i hi g hg)

theorem lift_pair (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (hj : j ∈ U++V) (ja : j ≠ a) (jb : j ≠ b) (hl : l ∈ U++V)
    (hi : i ∈ U++V) (hg : g ∈ U++V) (hu : u ∈ U++V) (hv : v ∈ U++V) :
    bounded (10^75*(per B:Int)*radius U V e r i g*radius U V e r u v)
      ((c*per A)*(c*per A)*third B a b j (row B l) (dir A i g) (dir A u v)) := by
  let M := (per B:Int)*radius U V e r i g*radius U V e r u v
  have pm := Int.le_of_lt (Int.mul_pos (Int.mul_pos s.pb (s.pr i g)) (s.pr u v))
  have diff := s.lift_diff a b hl hj (dir A i g) (dir A u v)
    ((c*per A)*(c*per A)) M pm (by
      intro x hx y hy
      have h := s.tri_bound ha hb ab hj ja jb hx hy hi hg hu hv
      simpa only [M,third,show ∀ z : Int, z^3=z*z*z by intro z; simp only [Int.pow_succ,Int.pow_zero,Int.one_mul],Int.mul_assoc,Int.mul_comm,
        Int.mul_left_comm] using h)
  rw [third_contract B a b j ja jb] at diff
  rw [Int.mul_assoc (10^75),Int.mul_assoc (10^75)]
  apply combine _ _ _ _ _ diff
  have h := s.pair ha hb ab hi hg hu hv
  simp only [Int.mul_assoc (10^71)] at h
  unfold bounded at *
  omega

theorem lift_one (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (hj : j ∈ U++V) (ja : j ≠ a) (jb : j ≠ b) (hl : l ∈ U++V)
    (hi : i ∈ U++V) (hg : g ∈ U++V) :
    bounded (10^75*(per B:Int)*radius U V e r i g)
      (c*per A*third B a b j (row B l) (row B l) (dir A i g)) := by
  let M := (per B:Int)*radius U V e r i g
  have pm := Int.le_of_lt (Int.mul_pos s.pb (s.pr i g))
  have diff := s.lift_diff a b hl hj (row B l) (dir A i g) (c*per A) M pm (by
    intro x hx y hy
    have h := s.lift_pair ha hb ab hj ja jb hl hx hy hi hg
    unfold third
    rw [tri_flip B _ _ _ (row B l) _ (range_nd n),← Int.mul_assoc (c*per A) (c*per A)]
    rw [bounded_iff]
    apply Int.le_trans ((bounded_iff _ _).mp h)
    have p := Int.mul_nonneg pm (Int.le_of_lt (s.pr x y))
    rw [show 10^75*(per B:Int)*radius U V e r x y*radius U V e r i g =
      10^75*(M*radius U V e r x y) by unfold M; ac_rfl]
    rw [Int.mul_assoc (10^240)]
    exact Int.mul_le_mul_of_nonneg_right (by decide) p)
  rw [third_contract B a b j ja jb] at diff
  rw [Int.mul_assoc (10^75)]
  exact combine _ _ _ _ (by
    have h := s.row_test ha hb ab hl hi hg
    rw [Int.mul_assoc (10^73)] at h
    exact h) diff

theorem lift_base (ha : a ∈ U++V) (hb : b ∈ U++V) (ab : a ≠ b)
    (hj : j ∈ U++V) (ja : j ≠ a) (jb : j ≠ b) (hl : l ∈ U++V) :
    (per B:Int) ≤ 2*third B a b j (row B l) (row B l) (row B l) ∧
    third B a b j (row B l) (row B l) (row B l) ≤ 2*(per B:Int) := by
  have diff := s.lift_diff a b hl hj (row B l) (row B l) 1 (per B) (Int.le_of_lt s.pb) (by
    intro x hx y hy
    have h := s.lift_one ha hb ab hj ja jb hl hx hy
    unfold third
    rw [Int.one_mul,← tri_rot B _ _ (row B l) (row B l) (dir A x y) (range_nd n),bounded_iff]
    apply Int.le_trans ((bounded_iff _ _).mp h)
    exact Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_right (by decide) (Int.le_of_lt s.pb)) (Int.le_of_lt (s.pr x y)))
  rw [third_contract B a b j ja jb,Int.one_mul,Int.one_mul] at diff
  have h := s.row_close ha hb ab hl hl
  unfold bounded at *
  omega
end Minc.Path.Stage
