import BinaryReduction
import EndpointReduction
import PathComplete
import PathCost
import MeanDirections
import PathMixed
import PathBox
import PathReduction
import GridSplit
import QuartScaled
import TriScaled
import TriPolarBound
import QuartPolar
import QuartDiagonal
import AllDirections
import Selection
import ExtremeDescent
import Compression
import Localization
import CutMass
import ControlledRigidity
import RawRigidity
import LocalTilt
import LocalSecond
import SupportEntry
import UnitPoint
import RowEstimate
import BandAverage
import BandPair
import FourBound
import FourNorm
import BandRatio
import SchurTriangle
import BandTransfer
import MixedDirection
import SmallBand
import TripleExpansion
import TripleBound
import Close
import GapTest
import Coordinate
import KernelPSD
import Transfer
import ThreeList
import Denominators
import SupportMinor
import Witness
import Exchange
import Contract
import Shuffle
import Local
import Average
import Cubic
import Schur
import Model
import Swap
import Sampling
import Cut


namespace Minc
open Sampling in
theorem local_sampling_bound {n k q m : Nat} {A : Matrix n}
    (ha : LocalMinimum A k q) (pool : List Nat) (terms : List Term)
    (hm : 0 < m) (hk : 0 < k) (size : pool.length = m * k)
    (valid : ∀ t ∈ terms, t.2.Nodup ∧ t.2.length = m)
    (outcomes : List (Matrix n)) (nonempty : 0 < outcomes.length)
    (ok : ∀ B ∈ outcomes, Regular B k ∧ changed A B ≤ m)
    (budget : q*m ≤ k)
    (law : total outcomes per * draws pool m = sampleNum pool k terms * outcomes.length) :
    per A * falling (m*k) m * m^m ≤ avgNum pool terms * pool.length^m := by
  apply Nat.le_of_not_lt
  intro drop
  obtain ⟨B,_,⟨hb,rows⟩,lt⟩ := exists_improvement pool k m (per A) terms hm hk size valid
    outcomes per (fun B => Regular B k ∧ changed A B ≤ m) ok nonempty law drop
  exact Nat.not_lt_of_ge (ha.2 B hb (Nat.le_trans (Nat.mul_le_mul_left q rows) budget)) lt

open Cubic Average in
theorem averaged_cancellation {ι V : Type} [Add V] [Sub V]
    (xs : List ι) (w B : ι → Int) (F : ι → ι → Int)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ B i) (diag : ∀ i, F i i = 0)
    (data : ∀ i j, i ≠ j → ∃ (T : Cubic.Form V) (p q z : V),
      T.L p q z = 0 ∧ F i j = -T.L p p z ∧ F j i = -T.L q q z ∧
      bounded (B i) (cube T z) ∧ bounded (B i) (cube T (z+(p-q))) ∧
      bounded (B i) (cube T (z-(p-q)))) :
    bounded (average xs w (fun i _ => B i)) (2 * average xs w F) := by
  apply Average.bound xs w F B hw hb diag
  intro i j ne
  obtain ⟨T,p,q,z,hz,hp,hq,h₀,h₁,h₂⟩ := data i j ne
  have h := pair_bound T p q z (B i) hz h₀ h₁ h₂
  unfold bounded at h
  omega

theorem concise_reduction (h : LocalRigidityBounds) : SparseDescent ∧ LargeDegree :=
  let s := sparse_of_local_rigidity h
  ⟨s, of_sparse s⟩
end Minc
