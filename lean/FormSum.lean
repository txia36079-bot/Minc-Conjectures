import Average
import Schur

namespace Minc.Schur
open Average
variable {ι κ : Type}

theorem linear_total (F : Vec ι → Int)
    (lin : ∀ c d x y, F (diff c d x y) = c * F x - d * F y)
    (xs : List κ) (w : κ → Int) (x : κ → Vec ι) :
    F (fun j => total xs (fun t => w t * x t j)) =
    total xs (fun t => w t * F (x t)) := by
  induction xs with
  | nil =>
    simpa [total, diff] using lin 0 0 (fun _ => 0) (fun _ => 0)
  | cons i xs ih =>
    have h : (fun j => total (i::xs) (fun t => w t * x t j)) =
        diff (w i) (-1) (x i) (fun j => total xs (fun t => w t * x t j)) := by
      funext j
      simp [total, diff, Int.neg_mul, Int.sub_neg]
    rw [h, lin, ih]
    simp [total, Int.neg_mul, Int.sub_neg]

variable (B : Form ι) (a : Vec ι) (xs : List κ) (w : κ → Int)
  (x : κ → Vec ι) (y : Vec ι)

theorem K_sum :
    B.K (fun j => total xs (fun t => w t * x t j)) y =
    total xs (fun t => w t * B.K (x t) y) :=
  linear_total (fun v => B.K v y) (fun c d u v => B.lin c d u v y) xs w x

theorem M_sum :
    M B a (fun j => total xs (fun t => w t * x t j)) y =
    total xs (fun t => w t * M B a (x t) y) :=
  linear_total (fun v => M B a v y) (fun c d u v => M_lin B a c d u v y) xs w x

theorem K_sum_right :
    B.K y (fun j => total xs (fun t => w t * x t j)) =
    total xs (fun t => w t * B.K y (x t)) := by
  rw [B.symm, K_sum]
  simp only [B.symm y]

theorem M_sum_right :
    M B a y (fun j => total xs (fun t => w t * x t j)) =
    total xs (fun t => w t * M B a y (x t)) := by
  rw [M_symm, M_sum]
  simp only [M_symm B a y]

end Minc.Schur
