import Std

namespace Minc

/-! Simultaneous induction on a discrete grid. All coordinates are tested
at the old time before any update is used. The core lemma already absorbs
the coordinate-dependent normalization into the bounds. -/
namespace Grid

def bounded (b x : Int) : Prop := -b ≤ x ∧ x ≤ b
 
theorem bounded_iff (b x : Int) : bounded b x ↔ (x.natAbs : Int) ≤ b := by
  unfold bounded
  omega

theorem bounded_scaled_iff (b a x : Int) (ha : 0 ≤ a) :
    bounded b (a*x) ↔ a*(x.natAbs : Int) ≤ b := by
  rw [bounded_iff, Int.natAbs_mul, Int.natCast_mul, Int.natAbs_of_nonneg ha]

private theorem advance (a b c d p : Int) (h : bounded a (p*b))
    (g : bounded c (p*(d-b))) : bounded (a+c) (p*d) := by
  unfold bounded at *
  rw [Int.mul_sub] at g
  omega

private theorem recover (x y b c N t : Int) (hn : 0 < N) (ht : 0 ≤ t)
    (le : t ≤ N) (cap : c ≤ N*b) (start : bounded b y)
    (diff : bounded (t*c) (N^2*(x-y))) : bounded (2*b) x := by
  unfold bounded at *
  have bn : 0 ≤ b := by omega
  have h := Int.le_trans (Int.mul_le_mul_of_nonneg_left cap ht)
    (Int.mul_le_mul_of_nonneg_right le (Int.mul_nonneg (Int.le_of_lt hn) bn))
  rw [← Int.mul_assoc N N b,show N*N = N^2 by
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]] at h
  have p : 0 < N^2 := Int.pow_pos hn
  have dx : -b ≤ x-y ∧ x-y ≤ b := by
    constructor <;> apply Int.le_of_mul_le_mul_left _ p
    · rw [Int.mul_neg]; omega
    · omega
  omega

theorem simultaneous {ι : Type} (F : ι → Nat → Int) (N : Nat)
    (B T : ι → Int) (start : ∀ i, bounded (B i) (F i 0))
    (cap : ∀ i, T i ≤ (N:Int)*B i)
    (step : ∀ t : Nat, t < N → (∀ i, bounded (2*B i) (F i t)) →
      ∀ i, bounded (T i) ((N:Int)^2*(F i (t+1)-F i t))) :
    ∀ t : Nat, t ≤ N → ∀ i,
      bounded ((t:Int)*T i) ((N:Int)^2*(F i t-F i 0)) ∧ bounded (2*B i) (F i t) := by
  intro t
  induction t with
  | zero =>
    intro _ i
    have h := start i
    unfold bounded at *
    simp only [Int.natCast_zero, Int.zero_mul, Int.sub_self, Int.mul_zero]
    omega
  | succ t ih =>
    intro le i
    have prev := ih (by omega)
    have inc := step t le (fun j => (prev j).2) i
    have dev : bounded (((t+1 : Nat):Int)*T i) ((N:Int)^2*(F i (t+1)-F i 0)) := by
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      have raw := advance _ (F i t-F i 0) (T i) (F i (t+1)-F i 0) _ (prev i).1
      rw [show F i (t+1)-F i 0-(F i t-F i 0) = F i (t+1)-F i t by omega] at raw
      exact raw inc
    exact ⟨dev,recover _ _ _ _ _ _ (by omega) (by omega) (by omega) (cap i) (start i) dev⟩

end Grid

open Grid

theorem grid_bound_family {ι : Type} (F : ι → Nat → Nat → Int) (N : Nat)
    (m : ι → Nat) (B E R : ι → Int)
    (start : ∀ i, bounded (B i*(N:Int)^m i) (F i N 0))
    (cap : ∀ i, (N:Int)*E i + R i ≤ (N:Int)*B i)
    (step : ∀ t : Nat, t < N →
      (∀ i, bounded (2*B i*(N:Int)^m i) (F i N t)) →
      ∀ i, bounded (((N:Int)*E i+R i)*(N:Int)^m i)
        ((N:Int)^2*(F i N (t+1)-F i N t))) :
    ∀ t : Nat, t ≤ N → ∀ i,
      bounded ((t:Int)*((N:Int)*E i+R i)*(N:Int)^m i)
        ((N:Int)^2*(F i N t-F i N 0)) ∧
      bounded (2*B i*(N:Int)^m i) (F i N t) := by
  have h (i : ι) : ((N:Int)*E i + R i)*(N:Int)^m i ≤ (N:Int)*(B i*(N:Int)^m i) := by
    rw [← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (cap i) (Int.pow_nonneg (Int.ofNat_nonneg N))
  simp only [Int.mul_assoc 2] at step
  intro t ht i
  rw [Int.mul_assoc (t:Int), Int.mul_assoc 2]
  exact simultaneous (fun j => F j N) N _ _ start h step t ht i

theorem grid_bound (F : Nat → Nat → Int) (N m : Nat) (B E R : Int)
    (start : bounded (B*(N:Int)^m) (F N 0))
    (cap : (N:Int)*E+R ≤ (N:Int)*B)
    (step : ∀ t : Nat, t < N → bounded (2*B*(N:Int)^m) (F N t) →
      bounded (((N:Int)*E+R)*(N:Int)^m) ((N:Int)^2*(F N (t+1)-F N t))) :
    ∀ t : Nat, t ≤ N →
      bounded ((t:Int)*((N:Int)*E+R)*(N:Int)^m) ((N:Int)^2*(F N t-F N 0)) ∧
      bounded (2*B*(N:Int)^m) (F N t) := by
  intro t ht
  exact grid_bound_family (fun _ : Unit => F) N (fun _ => m) (fun _ => B)
    (fun _ => E) (fun _ => R) (fun _ => start) (fun _ => cap)
    (fun j hj h _ => step j hj (h ())) t ht ()

end Minc
