import Std
namespace Minc.Grid
abbrev Field := Nat → Nat → Int
def delta (F : Field) (N t : Nat) := F N (t+1) - F N t

/-- Uniform first-order expansion on rational meshes after clearing N^m. -/
def Taylor (m : Nat) (F D : Field) : Prop :=
  ∃ C : Nat, ∀ N t : Nat, t < N →
    (F N t).natAbs ≤ C*N^m ∧
    N*(delta F N t).natAbs ≤ C*N^m ∧
    N*N*(delta F N t - D N t).natAbs ≤ C*N^m

theorem Taylor.const (x : Int) : Taylor 0 (fun _ _ => x) (fun _ _ => 0) := by
  exact ⟨x.natAbs,fun N t _ => by simp [delta]⟩

theorem Taylor.linear (x y : Int) :
    Taylor 1 (fun N t => N*x+t*y) (fun _ _ => y) := by
  refine ⟨x.natAbs+y.natAbs,?_⟩
  intro N t ht
  have d : delta (fun N t => N*x+t*y) N t = y := by
    simp only [delta,Int.natCast_succ,Int.add_mul,Int.one_mul]; omega
  rw [d,Nat.pow_one,Nat.add_mul]
  have := Int.natAbs_add_le ((N:Int)*x) ((t:Int)*y)
  rw [Int.natAbs_mul,Int.natAbs_mul,show (N:Int).natAbs = N from rfl,show (t:Int).natAbs = t from rfl] at this
  have := Nat.mul_le_mul_right y.natAbs (Nat.le_of_lt ht)
  rw [Nat.mul_comm x.natAbs,Nat.mul_comm y.natAbs,Int.sub_self]
  simp only [Int.natAbs_zero,Nat.mul_zero]
  omega
end Minc.Grid
