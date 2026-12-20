import PathScale
import VariationSplit
import HessianCancel
import TriCancel

namespace Minc.Path
open Grid Kernel Stable
variable {n : Nat}

def reference (A B : Matrix n) (W : List (Fin n)) (E L : Int) : Index n → Prop
  | .mass => ∃ j ∈ W, ∀ s ∈ W, s ≠ j →
      bounded E (H B s j (dir B j s) (meanDelta A W s))
  | .grad b u v => ∃ j ∈ W, j ≠ b ∧
      (∀ s ∈ W, s ≠ j → s ≠ b →
        bounded E (tri B ((rest b s).erase j) (List.finRange n)
          (dir B j s) (dir A u v) (meanDelta A W s))) ∧
      (b ∈ W → bounded L (H B b j (dir A u v) (meanDelta A W b)))
  | .form a b u v => ∃ j ∈ W, j ≠ a ∧ j ≠ b ∧
      (∀ s ∈ W, s ≠ j → s ≠ a → s ≠ b →
        bounded E (quart B (((rest a b).erase s).erase j) (List.finRange n)
          (dir B j s) (dir A u v) (dir A u v) (meanDelta A W s))) ∧
      (∀ s ∈ W, s ∈ [a,b] → bounded L (tri B ((rest a b).erase j) (List.finRange n)
        (dir A u v) (dir A u v) (meanDelta A W s)))

def changeBound (A : Matrix n) (ℓ : Nat) (E L : Int) : Index n → Int
  | .mass => 2*(ℓ:Int)*E
  | .grad _ _ _ => 2*((ℓ:Int)*E+L)
  | .form _ _ _ _ => 2*(per A:Int)*((ℓ:Int)*E+2*L)

theorem path_variation (A B : Matrix n) (U V : List (Fin n)) (nd : (U++V).Nodup)
    (ℓ : Nat) (hu : U.length = ℓ) (hv : V.length = ℓ) (E L : Int)
    (he : 0 ≤ E) (hl : 0 ≤ L) (i : Index n)
    (left : reference A B U E L i) (right : reference A B V E L i) :
    bounded (changeBound A ℓ E L i) (changeAt A B U V i) := by
  obtain ⟨nu,nv,_⟩ := List.pairwise_append.mp nd
  cases i with
  | mass =>
    obtain ⟨j,hj,c⟩ := left
    obtain ⟨k,hk,d⟩ := right
    have x := per_cancel A B U nu j hj E he c
    have y := per_cancel A B V nv k hk E he d
    rw [changeAt,variation_split A B U V nd,changeBound,bounded,Int.mul_assoc]
    simp only [hu,hv] at x y
    omega
  | grad b u v =>
    obtain ⟨j,hj,jb,c,g⟩ := left
    obtain ⟨k,hk,kb,d,h⟩ := right
    have x := hessian_cancel A B U b j (dir A u v) nu hj jb E L he hl c g
    have y := hessian_cancel A B V b k (dir A u v) nv hk kb E L he hl d h
    simp only [changeAt,changeBound,bounded,Cubic.bounded,gradChange,hu,hv] at x y ⊢
    omega
  | form a b u v =>
    obtain ⟨j,hj,ja,jb,c,g⟩ := left
    obtain ⟨k,hk,ka,kb,d,h⟩ := right
    have x := tri_cancel A B U a b j nu hj ja jb (dir A u v) E L he hl c g
    have y := tri_cancel A B V a b k nv hk ka kb (dir A u v) E L he hl d h
    simp only [changeAt,changeBound,bounded,formChange,hu,hv] at x y ⊢
    rw [Int.mul_comm 2 (per A:Int),Int.mul_assoc,← Int.mul_neg]
    exact ⟨Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_nonneg _),
      Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_nonneg _)⟩
end Minc.Path
