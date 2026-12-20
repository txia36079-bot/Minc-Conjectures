import Std

/-!
Section 5: symmetrizing the four-row estimate.
All quantities are integers after clearing common denominators.
F t v represents zᵀ M_t x_v. B t represents the pairwise error bound.
-/
namespace Minc.Average

variable {ι : Type}

def total (xs : List ι) (f : ι → Int) : Int := (xs.map f).sum

private theorem add (xs : List ι) (f g : ι → Int) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

private theorem mono (xs : List ι) (f g : ι → Int) (h : ∀ i, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_le_add (h x) ih

private theorem swap (xs ys : List ι) (f : ι → ι → Int) :
    total xs (fun i => total ys (f i)) =
    total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [total] using ih
  | cons x xs ih =>
    change total ys (f x) + total xs (fun i => total ys (f i)) =
      total ys (fun j => f x j + total xs (fun i => f i j))
    rw [add, ih]

def average (xs : List ι) (w : ι → Int) (F : ι → ι → Int) :=
  total xs (fun t => total xs (fun v => w t * w v * F t v))

theorem symmetrize (xs : List ι) (w : ι → Int) (F : ι → ι → Int) :
    average xs w (fun t v => F t v + F v t) = 2 * average xs w F := by
  unfold average
  simp only [Int.mul_add, add]
  have h := swap xs xs (fun t v => w t * w v * F t v)
  have e (t v : ι) : w t * w v * F v t = w v * w t * F v t := by rw [Int.mul_comm (w t)]
  have e2 : total xs (fun t => total xs (fun v => w t * w v * F v t)) =
      total xs (fun t => total xs (fun v => w v * w t * F v t)) :=
    congrArg (total xs) (funext (fun t => congrArg (total xs) (funext (e t))))
  rw [e2, ← h]
  omega

private theorem average_mono (xs : List ι) (w : ι → Int) (hw : ∀ i, 0 ≤ w i)
    (F G : ι → ι → Int) (h : ∀ i j, F i j ≤ G i j) :
    average xs w F ≤ average xs w G := by
  apply mono
  intro i
  apply mono
  intro j
  exact Int.mul_le_mul_of_nonneg_left (h i j) (Int.mul_nonneg (hw i) (hw j))

private theorem neg (xs : List ι) (f : ι → Int) :
    total xs (fun i => -f i) = -total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem bound (xs : List ι) (w : ι → Int) (F : ι → ι → Int) (B : ι → Int)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ B i) (diag : ∀ i, F i i = 0)
    (pair : ∀ i j, i ≠ j → -B i ≤ F i j + F j i ∧ F i j + F j i ≤ B i) :
    -average xs w (fun i _ => B i) ≤ 2 * average xs w F ∧
    2 * average xs w F ≤ average xs w (fun i _ => B i) := by
  have all (i j : ι) : -B i ≤ F i j + F j i ∧ F i j + F j i ≤ B i := by
    by_cases e : i = j
    · subst j
      rw [diag]
      have := hb i
      omega
    exact pair i j e
  rw [← symmetrize]
  constructor
  · have h := average_mono xs w hw (fun i _ => -B i)
      (fun i j => F i j + F j i) (fun i j => (all i j).1)
    simpa only [average, Int.mul_neg, neg] using h
  · exact average_mono xs w hw _ _ (fun i j => (all i j).2)

private theorem factor (xs : List ι) (w : ι → Int) (c : Int) :
    total xs (fun i => w i * c) = total xs w * c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.add_mul] at *
    rw [ih]

theorem marginal (xs : List ι) (w B : ι → Int) :
    average xs w (fun i _ => B i) = total xs (fun i => w i * B i) * total xs w := by
  have h (i : ι) :
      total xs (fun j => w i * w j * B i) = w i * B i * total xs w := by
    rw [Int.mul_comm _ (total xs w), ← factor]
    apply congrArg (total xs)
    funext j
    rw [Int.mul_comm (w i), Int.mul_assoc]
  unfold average
  simp only [h, factor]

end Minc.Average
