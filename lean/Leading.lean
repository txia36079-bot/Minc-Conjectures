import Perturb
namespace Minc.Hessian
def mag (x : Int) : Int := x.natAbs
theorem mag_nn (x : Int) : 0 ≤ mag x := Int.ofNat_nonneg _
theorem mag_mul (x y : Int) : mag (x*y) = mag x * mag y := by simp [mag, Int.natAbs_mul]
theorem mag_add (x y : Int) : mag (x+y) ≤ mag x + mag y := by
  unfold mag
  exact_mod_cast Int.natAbs_add_le x y

/-- Integer estimate of the error in a degree d leading term. -/
def Leading (d : Nat) (f : Nat → Int) (a : Int) : Prop :=
  ∃ C : Int, 0 ≤ C ∧ ∀ N : Nat, 1 ≤ N →
    mag (f N - (N : Int)^d * a) * (N : Int) ≤ C * (N : Int)^d

namespace Leading
variable {d e : Nat} {f g h : Nat → Int} {a b c : Int}

theorem add (ha : Leading d f a) (hb : Leading d g b) :
    Leading d (fun N => f N + g N) (a+b) := by
  obtain ⟨C,hC,H⟩ := ha
  obtain ⟨D,hD,K⟩ := hb
  refine ⟨C+D, Int.add_nonneg hC hD, ?_⟩
  intro N hn
  have eq : f N + g N - (N : Int)^d * (a+b) =
      (f N - (N : Int)^d*a) + (g N - (N : Int)^d*b) := by rw [Int.mul_add]; omega
  rw [eq, Int.add_mul]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right (mag_add _ _) (Int.ofNat_nonneg N))
  rw [Int.add_mul]
  exact Int.add_le_add (H N hn) (K N hn)

theorem sum {α : Type} (xs : List α) (F : α → Nat → Int) (A : α → Int)
    (H : ∀ i, Leading d (F i) (A i)) :
    Leading d (fun N => (xs.map fun i => F i N).sum) (xs.map A).sum := by
  induction xs with
  | nil => exact ⟨0, by decide, by simp [mag]⟩
  | cons x xs ih => exact (H x).add ih

theorem const (a : Int) : Leading 0 (fun _ => a) a := by
  exact ⟨0, by decide, by simp [mag]⟩

private theorem bound {D s y t : Int} (hs : 0 ≤ s) (ht : 1 ≤ t)
    (H : mag (y - s*b) * t ≤ D * s) : mag y ≤ (D + mag b) * s := by
  have h := Int.mul_le_mul_of_nonneg_left ht (mag_nn (y-s*b))
  rw [Int.mul_one] at h
  have h' := mag_add (y-s*b) (s*b)
  rw [Int.sub_add_cancel, mag_mul, show mag s = s from Int.natAbs_of_nonneg hs] at h'
  rw [Int.add_mul, Int.mul_comm (mag b)]
  exact Int.le_trans h' (Int.add_le_add (Int.le_trans h H) (Int.le_refl _))

theorem mul (ha : Leading d f a) (hb : Leading e g b) :
    Leading (d+e) (fun N => f N * g N) (a*b) := by
  obtain ⟨C,hC,H⟩ := ha
  obtain ⟨D,hD,K⟩ := hb
  refine ⟨C*(D+mag b) + mag a * D,
    Int.add_nonneg (Int.mul_nonneg hC (Int.add_nonneg hD (mag_nn b)))
      (Int.mul_nonneg (mag_nn a) hD), ?_⟩
  intro N hn
  have hn' : 0 < (N : Int) := by omega
  have he : (N : Int)^(d+e) = (N : Int)^d * (N : Int)^e := by
    rw [← Int.natCast_pow, Nat.pow_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]
  rw [he]
  let s := (N : Int)^d
  let t := (N : Int)^e
  have hs : 0 ≤ s := Int.le_of_lt (Int.pow_pos hn')
  have ht : 0 ≤ t := Int.le_of_lt (Int.pow_pos hn')
  have hg := bound ht (show 1 ≤ (N : Int) by omega) (K N hn)
  have eq : f N * g N - s*t*(a*b) =
      (f N - s*a) * g N + (s*a)*(g N - t*b) := by
    rw [Int.sub_mul, Int.mul_sub, show s*t*(a*b) = s*a*(t*b) by ac_rfl]
    omega
  rw [eq, Int.add_mul]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right (mag_add _ _) (Int.ofNat_nonneg N))
  rw [Int.add_mul, mag_mul, mag_mul, mag_mul, show mag s = s from Int.natAbs_of_nonneg hs]
  apply Int.add_le_add
  · calc
      _ = mag (f N - s*a) * N * mag (g N) := by ac_rfl
      _ ≤ (C*s) * ((D + mag b)*t) :=
        Int.mul_le_mul (H N hn) hg (mag_nn _) (Int.mul_nonneg hC hs)
      _ = _ := by unfold s t; ac_rfl
  · calc
      _ = (s * mag a) * (mag (g N - t*b) * N) := by ac_rfl
      _ ≤ (s * mag a) * (D*t) :=
        Int.mul_le_mul_of_nonneg_left (K N hn) (Int.mul_nonneg hs (mag_nn a))
      _ = _ := by unfold s t; ac_rfl

theorem sub (ha : Leading d f a) (hb : Leading d g b) :
    Leading d (fun N => f N - g N) (a-b) := by
  have h' := (const (-1)).mul hb
  simp only [Nat.zero_add, Int.neg_mul, Int.one_mul] at h'
  simpa only [Int.sub_eq_add_neg] using ha.add h'

theorem positive (ha : Leading d f a) (pa : 0 < a) :
    ∃ K : Nat, ∀ N : Nat, K ≤ N → 0 < f N := by
  obtain ⟨C,hC,H⟩ := ha
  refine ⟨C.toNat+1, ?_⟩
  intro N hn
  have p : 0 < (N : Int) := by omega
  have hs : 0 < (N : Int)^d := Int.pow_pos p
  have lt := Int.mul_lt_mul_of_pos_right (show C < (N : Int) by omega) hs
  have tmp := Int.lt_of_le_of_lt (H N (by omega)) lt
  rw [Int.mul_comm (mag _)] at tmp
  have small := Int.lt_of_mul_lt_mul_left tmp (Int.le_of_lt p)
  have large := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) (Int.le_of_lt hs)
  rw [Int.mul_one] at large
  unfold mag at small
  omega

theorem cauchy (ha : Leading d f a) (hb : Leading d g b) (hc : Leading d h c)
    (pa : 0 < a) (ineq : ∀ N : Nat, 1 ≤ N → 0 < f N → f N*g N ≤ h N*h N) :
    a*b ≤ c*c := by
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨K,hK⟩ := ha.positive pa
  obtain ⟨L,hL⟩ := ((ha.mul hb).sub (hc.mul hc)).positive (by omega)
  have x := ineq (K+L+1) (by omega) (hK _ (by omega))
  have y := hL (K+L+1) (by omega)
  omega

end Leading

variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

theorem form_leading (x y : Fin n → Int) :
    Leading rs.length (fun N => form (bump A N) rs cs x y) (form A rs cs x y) := by
  obtain ⟨C,hC,H⟩ := weight_bound A rs cs
  unfold form
  apply Leading.sum
  intro i
  apply Leading.sum
  intro j
  have h : Leading rs.length (fun N => (weight (bump A N) rs cs i j : Int))
      (weight A rs cs i j : Int) := by
    refine ⟨C,hC,?_⟩
    intro N hn
    rw [mag, Int.natAbs_of_nonneg (H N hn i j).1]
    exact (H N hn i j).2
  simpa only [Nat.zero_add] using (Leading.const (x i * y j)).mul h

theorem cauchy_of_bump (a x : Fin n → Int) (pa : 0 < form A rs cs a a)
    (ineq : ∀ N : Nat, 1 ≤ N → 0 < form (bump A N) rs cs a a →
      form (bump A N) rs cs a a * form (bump A N) rs cs x x ≤
      form (bump A N) rs cs a x * form (bump A N) rs cs a x) :
    form A rs cs a a * form A rs cs x x ≤ form A rs cs a x * form A rs cs a x :=
  Leading.cauchy (form_leading A rs cs a a) (form_leading A rs cs x x)
    (form_leading A rs cs a x) pa ineq

end Minc.Hessian
