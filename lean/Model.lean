import Std
namespace Minc
abbrev Matrix (n : Nat) := Fin n → Fin n → Nat
variable {n : Nat}

def expand (A : Matrix n) : List (Fin n) → List (Fin n) → Nat
  | [], cs => if cs.isEmpty then 1 else 0
  | r :: rs, cs => (cs.map fun j => A r j * expand A rs (cs.erase j)).sum

def minor (A : Matrix n) (rows cols : List (Fin n)) :=
  expand A ((List.finRange n).filter fun r => !rows.contains r)
    ((List.finRange n).filter fun c => !cols.contains c)

def per (A : Matrix n) := expand A (List.finRange n) (List.finRange n)

def Regular (A : Matrix n) (k : Nat) : Prop :=
  (∀ r, ((List.finRange n).map (A r)).sum = k) ∧
  (∀ j, ((List.finRange n).map fun r => A r j).sum = k)

def Simple (A : Matrix n) : Prop := ∀ r j, A r j ≤ 1
def Minimal (A : Matrix n) (k : Nat) : Prop :=
  Regular A k ∧ ∀ B : Matrix n, Regular B k → per A ≤ per B

def LargeDegree : Prop :=
  ∃ K : Nat, 0 < K ∧ ∀ k n : Nat, K ≤ k → k ≤ n →
    ∀ A : Matrix n, Minimal A k → Simple A

def changed (A B : Matrix n) :=
  ((List.finRange n).filter fun r => (List.finRange n).any fun j => A r j != B r j).length

def SparseDescent : Prop :=
  ∀ q : Nat, 0 < q → ∃ K : Nat, 0 < K ∧ ∀ k n : Nat, K ≤ k → k ≤ n →
    ∀ A : Matrix n, Regular A k → ¬ Simple A →
      ∃ B : Matrix n, Regular B k ∧ per B < per A ∧ q * changed A B ≤ k

theorem of_sparse (h : SparseDescent) : LargeDegree := by
  obtain ⟨K,hK,step⟩ := h 1 (by decide)
  refine ⟨K,hK,?_⟩
  intro k n hk hn A hm
  apply Classical.byContradiction
  intro bad
  obtain ⟨B,hB,drop,_⟩ := step k n hk hn A hm.1 bad
  exact Nat.not_lt_of_ge (hm.2 B hB) drop
end Minc

namespace Minc
variable {n : Nat}

/-- Delta times the permanent. -/
def deltaNum (A : Matrix n) (k : Nat) (u s i a : Fin n) : Int :=
  let G := fun r j => (minor A [r] [j] : Int)
  (k : Int)^2 * (G u i - G s i - G u a + G s a)

/-- Precise missing bounds of Section 6. Errors are in units of 1/P. -/
def RigidityBounds : Prop :=
  ∃ K : Nat, 0 < K ∧ ∀ k n : Nat, K ≤ k → k ≤ n →
    ∀ A : Matrix n, Minimal A k → ∀ u i, 2 ≤ A u i →
      ∃ (s a : Fin n) (e₁ e₂ : Nat),
        A s i = 0 ∧ A u a < A s a ∧ e₁ + e₂ < per A ∧
        ((A u i : Int) - A u a + A s a) * per A ≤ deltaNum A k u s i a + e₁ ∧
        deltaNum A k u s i a ≤ 2 * (per A : Int) + e₂

theorem of_rigidity (h : RigidityBounds) : LargeDegree := by
  obtain ⟨K,hK,step⟩ := h
  refine ⟨K,hK,?_⟩
  intro k n hk hn A hm u i
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨s,a,e,f,_,ha,he,hl,hu⟩ := step k n hk hn A hm u i bad
  have m : (3 : Int) ≤ (A u i : Int) - A u a + A s a := by omega
  have b := Int.mul_le_mul_of_nonneg_right m (Int.ofNat_nonneg (per A))
  omega
end Minc
