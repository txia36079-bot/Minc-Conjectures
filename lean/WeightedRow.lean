import BandAverage

namespace Minc.Kernel
variable {n : Nat} (A : Matrix n) (u s i : Fin n)

def meanNumerator (b : Fin n → Int) (j : Fin n) :=
  Average.total (rest u s) (fun t => (A t i : Int)*b t*b t*row A t j)

/-- A weighted combination of rows can be contracted one row at a time. -/
theorem weighted_rows (B : Schur.Form (Fin n)) (w : Fin n → Int)
    (xs : List (Fin n)) (z : Fin n → Int) :
    B.K (fun j => Average.total xs (fun t => w t * row A t j)) z =
      Average.total xs (fun t => w t * B.K (row A t) z) := by
  induction xs with
  | nil =>
    have e : (fun _ : Fin n => (0 : Int)) = Schur.diff 0 0 z z := by
      funext j; simp [Schur.diff]
    change B.K (fun _ => 0) z = 0
    rw [e,B.lin]
    simp
  | cons a xs ih =>
    let y := fun j => Average.total xs (fun t => w t * row A t j)
    have e : (fun j => Average.total (a::xs) (fun t => w t * row A t j)) =
        Schur.diff (w a) (-1) (row A a) y := by
      funext j
      change w a * row A a j + y j = w a * row A a j - (-1) * y j
      rw [Int.neg_mul,Int.one_mul,Int.sub_neg]
    rw [e,B.lin,Int.neg_mul,Int.one_mul,Int.sub_neg]
    exact congrArg (fun v => w a * B.K (row A a) z + v) ih

theorem unit_row_value (t : Fin n) (ht : t ∈ rest u s) :
    H A u s (row A t) (unitZ i) = gNum A u s t i := by
  have h : t ≠ u ∧ t ≠ s := by simpa [rest,Laplace.member] using ht
  unfold H
  rw [show rest u s = ((List.finRange n).erase u).erase s from (double_erase u s).symm]
  exact g_contract A u s t i h.1 h.2

/-- With bₜgₜ = D on the column support, the h-coordinate of the mean numerator equals D
times the total weight. -/
theorem mean_value (b : Fin n → Int) (D : Int)
    (hb : ∀ t ∈ rest u s, 0 < A t i → b t * gNum A u s t i = D) :
    H A u s (unitZ i) (meanNumerator A u s i b) =
      D * Average.total (rest u s) (fun t => (A t i : Int)*b t) := by
  let B := background A u s
  let w := fun t => (A t i : Int)*b t*b t
  change B.K (unitZ i) (fun j => Average.total (rest u s) (fun t => w t * row A t j)) = _
  rw [B.symm,weighted_rows]
  have aux (xs : List (Fin n)) (sub : xs ⊆ rest u s) :
      Average.total xs (fun t => w t * B.K (row A t) (unitZ i)) =
      D * Average.total xs (fun t => (A t i : Int)*b t) := by
    induction xs with
    | nil => simp [Average.total]
    | cons a xs ih =>
      have ha := sub (List.mem_cons.mpr (Or.inl rfl))
      have ea : B.K (row A a) (unitZ i) = gNum A u s a i := unit_row_value A u s i a ha
      have step : w a * B.K (row A a) (unitZ i) = D * ((A a i : Int)*b a) := by
        unfold w
        by_cases zero : A a i = 0
        · simp [zero]
        rw [ea,Int.mul_assoc _ (b a) (gNum A u s a i),hb a ha (Nat.pos_of_ne_zero zero),Int.mul_comm]
      have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [Average.total,List.map_cons,List.sum_cons,Int.mul_add,step] at tail ⊢
      rw [tail]
  exact aux _ (fun _ h => h)

end Minc.Kernel
