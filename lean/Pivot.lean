import Hessian
import Schur

/-! Change of positive pivot in a symmetric integral bilinear form. -/
namespace Minc.Schur
variable {ι : Type} (F : Form ι)

private theorem sq_pos {z : Int} (hz : z ≠ 0) : 0 < z*z := by
  by_cases h : 0 < z
  · exact Int.mul_pos h h
  · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)

theorem transport (a b : Vec ι)
    (orth : ∀ x, F.K x a = 0 → F.K x x ≤ 0) (hb : 0 < F.K b b)
    (x : Vec ι) (hx : F.K x b = 0) : F.K x x ≤ 0 := by
  have nz : F.K b a ≠ 0 := fun e => Int.not_le_of_gt hb (orth b e)
  let y := diff (F.K b a) (F.K x a) x b
  have hy : F.K y a = 0 := by
    unfold y
    rw [F.lin, Int.mul_comm, Int.sub_self]
  have hyx : F.K y x = F.K b a * F.K x x := by
    unfold y
    rw [F.lin, F.symm b x, hx, Int.mul_zero, Int.sub_zero]
  have hyb : F.K y b = -(F.K x a * F.K b b) := by
    unfold y
    rw [F.lin, hx, Int.mul_zero, Int.zero_sub]
  have h := orth y hy
  have line : F.K y y = F.K b a * F.K x y - F.K x a * F.K b y :=
    F.lin _ _ _ _ y
  rw [line, F.symm x y, F.symm b y, hyx, hyb, Int.mul_neg,
    ← Int.mul_assoc, ← Int.mul_assoc] at h
  have z : 0 ≤ F.K x a * F.K x a := by
    by_cases he : F.K x a = 0
    · simp [he]
    · exact Int.le_of_lt (sq_pos he)
  have hz := Int.mul_nonneg z (Int.le_of_lt hb)
  apply Int.le_of_mul_le_mul_left _ (sq_pos nz)
  rw [Int.mul_zero]
  omega

theorem reverse_cauchy (a b : Vec ι)
    (orth : ∀ x, F.K x a = 0 → F.K x x ≤ 0) (hb : 0 < F.K b b)
    (x : Vec ι) : F.K x x * F.K b b ≤ F.K b x * F.K b x := by
  rw [Int.mul_comm (F.K x x)]
  exact Int.le_of_sub_nonneg (psd F b hb (transport F a b orth hb) x)

end Minc.Schur

namespace Minc.Hessian
variable {n : Nat} (A : Matrix n) (rs cs : List (Fin n))

private theorem sum_add_int (xs : List (Fin n)) (f g : Fin n → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_exchange_int (xs ys : List (Fin n)) (f : Fin n → Fin n → Int) :
    (xs.map (fun i => (ys.map (f i)).sum)).sum =
    (ys.map (fun j => (xs.map (fun i => f i j)).sum)).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa using ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, sum_add_int]

theorem sum_lin_int (xs : List (Fin n)) (c d : Int) (f g : Fin n → Int) :
    (xs.map (fun x => c * f x - d * g x)).sum =
    c * (xs.map f).sum - d * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]; omega

theorem form_symm (x y : Fin n → Int) : form A rs cs x y = form A rs cs y x := by
  unfold form
  rw [sum_exchange_int cs cs (fun i j => x i * y j * (weight A rs cs i j : Int))]
  congr 2
  funext j
  congr 2
  funext i
  rw [symm A rs cs i j, Int.mul_comm (x i)]

theorem form_lin (c d : Int) (x y z : Fin n → Int) :
    form A rs cs (Schur.diff c d x y) z =
      c * form A rs cs x z - d * form A rs cs y z := by
  simp only [form, Schur.diff, Int.sub_mul, Int.mul_assoc, sum_lin_int]

def asForm : Schur.Form (Fin n) where
  K := form A rs cs
  symm := form_symm A rs cs
  lin := form_lin A rs cs

theorem pivot (a b : Fin n → Int) (_ha : 0 < form A rs cs a a)
    (orth : ∀ x, form A rs cs x a = 0 → form A rs cs x x ≤ 0)
    (hb : 0 < form A rs cs b b) (x : Fin n → Int) :
    form A rs cs x x * form A rs cs b b ≤ form A rs cs b x * form A rs cs b x :=
  Schur.reverse_cauchy (asForm A rs cs) a b orth hb x

end Minc.Hessian
