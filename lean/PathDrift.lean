import PathScale
import GridDrift

namespace Minc.Path
open Grid
variable {n : Nat}

/-- Drift from the original table after clearing denominators. -/
def Drift (A B : Matrix n) (U V : List (Fin n)) (e r T c : Int) : Prop :=
  ∀ i, valid (U++V) i →
    bounded (scale A U V e r i * c^degree i)
      (T*(value A B i - c^degree i*value A A i))

def SmallStep (A B : Matrix n) (U V : List (Fin n)) (e r T c : Int) (N : Nat) : Prop :=
  ∀ i, valid (U++V) i →
    bounded (scale A U V e r i * c^degree i)
      (2*T*N*changeAt A B U V i)

private theorem rearrange (s : Int) (N l m : Nat) :
    s*(l:Int)^m*(N:Int)^m = s*((N:Int)*l)^m := by
  have h : ((N:Int)*l)^m = (l:Int)^m*(N:Int)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Int.pow_succ,ih,Int.pow_succ,Int.pow_succ]; ac_rfl
  rw [h,Int.mul_assoc]

theorem propagate (A : Matrix n) (U V : List (Fin n)) (e r T : Int)
    (nd : (U++V).Nodup) (size : U.length = V.length) (pos : 0 < U.length)
    (hp : 0 < per A) (he : 0 < e) (hr : 0 < r)
    (step : ∀ N t : Nat, t < N →
      Drift A (meanPath A U V N t) U V e r T ((N:Int)*U.length) →
      SmallStep A (meanPath A U V N t) U V e r T ((N:Int)*U.length) N) :
    ∃ K : Nat, ∀ N : Nat, K ≤ N → ∀ t : Nat, t ≤ N →
      Drift A (meanPath A U V N t) U V e r T ((N:Int)*U.length) := by
  let I := U++V
  let F : Coord I → Field := fun i N t => 2*T*value A (meanPath A U V N t) i.val
  let D : Coord I → Field := fun i N t => 2*T*changeAt A (meanPath A U V N t) U V i.val
  let m : Coord I → Nat := fun i => degree i.val
  let E : Coord I → Int := fun i => scale A U V e r i.val * (U.length:Int)^m i
  have p (i : Coord I) : 0 < E i :=
    Int.mul_pos (scale_pos A U V hp he hr _) (Int.pow_pos (Int.ofNat_pos.mpr pos))
  have tay (i : Coord I) : Taylor (m i) (F i) (D i) :=
    (taylor A U V nd i.val).scale (2*T)
  obtain ⟨l,all⟩ := finite_coord I
  have aux (N t : Nat) (box : ∀ i, bounded (2*E i*(N:Int)^m i) (F i N t-F i N 0)) :
      Drift A (meanPath A U V N t) U V e r T ((N:Int)*U.length) := by
    intro j hj
    have b := box ⟨j,hj⟩
    simp only [F,E,m, start A U V N size j hj,Int.mul_assoc 2,← Int.mul_sub] at b
    rw [rearrange] at b
    unfold bounded at *
    omega
  have inc (N t : Nat) (ht : t < N)
      (box : ∀ i, bounded (2*E i*(N:Int)^m i) (F i N t-F i N 0)) (i : Coord I) :
      bounded (E i*(N:Int)^m i) ((N:Int)*D i N t) := by
    unfold E D m
    rw [rearrange,Int.mul_left_comm (N:Int),← Int.mul_assoc]
    exact step N t ht (aux N t box) i.val i.property
  obtain ⟨K,h⟩ := control_drift l all F D m (fun i => 2*E i) E tay
    (fun i => Int.le_of_lt (p i)) (fun i => by change E i < 2*E i; have := p i; omega) inc
  refine ⟨K,?_⟩
  intro N hn t ht
  apply aux
  intro i
  have b := h N hn t ht i
  have := Int.mul_le_mul_of_nonneg_right (show E i+1 ≤ 2*E i by have := p i; omega)
    (Int.pow_nonneg (m := m i) (Int.ofNat_nonneg N))
  unfold bounded at *
  omega
end Minc.Path
