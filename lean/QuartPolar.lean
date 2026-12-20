import QuartAlgebra

namespace Minc.Stable
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

def quartDiag (v : Fin n → Int) := quart A rs cs v v v v

private theorem first_diff (hc : cs.Nodup) (x w : Fin n → Int) :
    quartDiag A rs cs (fun i => x i + w i) - quartDiag A rs cs (fun i => x i - w i) =
    8*(quart A rs cs x x x w + quart A rs cs x w w w) := by
  simp only [quartDiag,quart_add,quart_add₂,quart_add₃,quart_add₄,
    quart_sub,quart_sub₂,quart_sub₃,quart_sub₄,hc,quart_flip,quart_middle,quart_swap]
  omega

private theorem second_diff (hc : cs.Nodup) (x z w : Fin n → Int) :
    (quartDiag A rs cs (fun i => x i + z i + w i) - quartDiag A rs cs (fun i => x i + z i - w i)) -
    (quartDiag A rs cs (fun i => x i - z i + w i) - quartDiag A rs cs (fun i => x i - z i - w i)) =
    16*(3*quart A rs cs x x z w + quart A rs cs z z z w + quart A rs cs z w w w) := by
  rw [first_diff A rs cs hc (fun i => x i + z i) w,
    first_diff A rs cs hc (fun i => x i - z i) w]
  simp only [quart_add,quart_add₂,quart_add₃,quart_add₄,quart_sub,quart_sub₂,quart_sub₃,quart_sub₄,hc,quart_flip,quart_middle,quart_swap]
  omega

/-- The eight corners, with the sign of the first direction fixed. -/
def corner (x y z w : Fin n → Int) (b c d : Bool) : Fin n → Int :=
  fun i =>
    let p := if b then x i + y i else x i - y i
    let q := if c then p + z i else p - z i
    if d then q + w i else q - w i

theorem quart_polar_identity (hc : cs.Nodup) (x y z w : Fin n → Int) :
    let f := fun b c d => quartDiag A rs cs (corner x y z w b c d)
    ((f true true true - f true true false) - (f true false true - f true false false)) -
    ((f false true true - f false true false) - (f false false true - f false false false)) =
      192 * quart A rs cs x y z w := by
  dsimp only
  unfold corner
  simp only [if_true,if_false,Bool.false_eq_true]
  rw [second_diff A rs cs hc (fun i => x i + y i) z w,
    second_diff A rs cs hc (fun i => x i - y i) z w]
  simp only [quart_add,quart_add₂,quart_add₃,quart_add₄,quart_sub,quart_sub₂,quart_sub₃,quart_sub₄,hc,quart_flip,quart_middle,quart_swap]
  omega

/-- An absolute diagonal bound on the eight corners controls the
mixed contraction. The coefficient is 192/8 = 24. -/
theorem quart_polar (hc : cs.Nodup) (x y z w : Fin n → Int) (B : Int)
    (bound : ∀ b c d : Bool, -B ≤ quartDiag A rs cs (corner x y z w b c d) ∧
      quartDiag A rs cs (corner x y z w b c d) ≤ B) :
    -B ≤ 24*quart A rs cs x y z w ∧ 24*quart A rs cs x y z w ≤ B := by
  have ident := quart_polar_identity A rs cs hc x y z w
  dsimp only at ident
  have h₁ := bound true true true
  have h₂ := bound true true false
  have h₃ := bound true false true
  have h₄ := bound true false false
  have h₅ := bound false true true
  have h₆ := bound false true false
  have h₇ := bound false false true
  have h₈ := bound false false false
  omega

end Minc.Stable
