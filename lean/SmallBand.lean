import GContract
import Cancellation
import Denominators
import Relative
import RowGap
namespace Minc

private theorem unsquare (x y : Int) (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  apply Int.le_of_not_gt
  intro bad
  have a := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt bad) hy
  have b := Int.mul_lt_mul_of_pos_left bad (Int.lt_of_le_of_lt hy bad)
  omega

theorem cross_estimate (P m U G R X : Int)
    (h : P*P*R ≤ 400*(m*m)*(U*U)) (e : X*X ≤ R*(G*G))
    (hm : 0 ≤ m) (hu : 0 < U) (hg : 0 < G) :
    -(20*m*(U*G)) ≤ P*X ∧ P*X ≤ 20*m*(U*G) := by
  have pos := Int.mul_pos hu hg
  have nn : 0 ≤ 20*m*(U*G) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hm) (Int.le_of_lt pos)
  have sq : 0 ≤ P*P := by
    by_cases p : 0 ≤ P
    · exact Int.mul_nonneg p p
    have b : 0 ≤ -P := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg b b
  have l := Int.mul_le_mul_of_nonneg_left e sq
  rw [← Int.mul_assoc (P*P) R] at l
  have w := Int.le_trans l (Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg
    (Int.le_of_lt hg) (Int.le_of_lt hg)))
  have bound : P*X*(P*X) ≤ 20*m*(U*G)*(20*m*(U*G)) := by
    simpa only [show (400:Int) = 20*20 by decide,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using w
  have lft := unsquare (-(P*X)) _ nn (by simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using bound)
  exact ⟨by omega, unsquare _ _ nn bound⟩

variable {n k q : Nat} {A : Matrix n} {u s t : Fin n} {m : Int}

structure BandTriple (A : Matrix n) (k : Nat) (m : Int) (u s t : Fin n) : Prop where
  us : u ≠ s
  ut : u ≠ t
  st : s ≠ t
  width : 20*m < per A
  floor : (per A : Int)*per A ≤ (k:Int)*(m*m)
  a : InBand A m u s
  b : InBand A m u t
  c : InBand A m s u
  d : InBand A m s t
  e : InBand A m t u
  f : InBand A m t s

namespace BandTriple
theorem nonneg (h : BandTriple A k m u s t) : 0 ≤ m := by
  have a := h.a
  unfold InBand at a
  omega

theorem relative (h : BandTriple A k m u s t) (hm : LocalMinimum A k q)
    (hk : 2 ≤ k) (budget : q*3 ≤ k) :
    (per A : Int)*per A * rowGap A u s t ≤
    400*(m*m)*((overlapNum A u t : Int)*overlapNum A u t) := by
  have mm := h.nonneg
  have w := h.width
  have p : 0 < k := by omega
  obtain ⟨g,e⟩ := hm.triple_error p budget h.us h.ut h.st (m := m) (by omega)
    h.a h.b h.c h.d h.e h.f
  have a := h.a
  have b := h.b
  unfold InBand at a b
  unfold rowGap
  rw [Int.mul_comm (overlapNum A u s : Int)]
  exact relative_gap _ _ _ _ _ _ (Int.ofNat_pos.mpr p) mm (by omega) (by omega)
    h.floor (by omega) (by omega) g e

theorem coordinate (h : BandTriple A k m u s t) (hm : LocalMinimum A k q)
    (hk : 2 ≤ k) (budget : q*3 ≤ k) (i : Fin n) :
    let scale := 20*m*((overlapNum A u t : Int)*minor A [u] [i]);
    -scale ≤ (per A : Int)*rowTilt A u s t i ∧ (per A : Int)*rowTilt A u s t i ≤ scale := by
  have b : q*2 ≤ k := by omega
  have pd : 0 < overlapNum A u s := Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower b hk u s)
  have pu : 0 < overlapNum A u t := Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower b hk u t)
  exact cross_estimate _ _ _ _ _ _ (h.relative hm hk budget)
    (row_gap_bound A u s t i h.us pd) h.nonneg (Int.ofNat_pos.mpr pu)
    (Int.ofNat_pos.mpr (hm.minor_pos b hk u i))

theorem g_pos (h : BandTriple A k m u s t) (hm : LocalMinimum A k q)
    (hk : 2 ≤ k) (budget : q*3 ≤ k) (i : Fin n) :
    0 < Kernel.bilinear A u s t i (Kernel.row A t) (Kernel.row A t) := by
  rw [← g_contract A u s t i h.ut.symm h.st.symm]
  change 0 < rowCross A u s t i
  have b : q*2 ≤ k := by omega
  have pu : 0 < overlapNum A u t := Nat.lt_of_lt_of_le (by omega) (hm.overlap_lower b hk u t)
  have sep := Int.mul_lt_mul_of_pos_right h.width (Int.mul_pos (Int.ofNat_pos.mpr pu)
    (Int.ofNat_pos.mpr (hm.minor_pos b hk u i)))
  have upper := (h.coordinate hm hk budget i).2
  unfold rowTilt at upper
  rw [Int.mul_sub] at upper
  apply Int.lt_of_not_ge
  intro le
  have z := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left le
    (Int.ofNat_nonneg (overlapNum A u s))) (Int.ofNat_nonneg (per A))
  simp only [Int.mul_zero] at z
  omega
end BandTriple
end Minc
