import Energy
import Poisson
import Graph
namespace Minc.Graph
variable {n : Nat}
abbrev Vec (n : Nat) := Fin n → Int
abbrev Weights (n : Nat) := Fin n → Fin n → Int
def degree (l : List (Fin n)) (W : Weights n) (i : Fin n) := sum l (W i)
def act (l : List (Fin n)) (W : Weights n) (x : Vec n) (i : Fin n) :=
  degree l W i * x i - lap l W x i
private theorem plus (l : List (Fin n)) (f g : Vec n) :
    sum l (fun i => f i + g i) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sum,List.map_cons,List.sum_cons] at *; omega
private theorem minus (l : List (Fin n)) (f g : Vec n) :
    sum l (fun i => f i - g i) = sum l f - sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sum,List.map_cons,List.sum_cons] at *; omega
private theorem scale (l : List (Fin n)) (f : Vec n) (c : Int) :
    sum l (fun i => c * f i) = c * sum l f := by
  induction l with
  | nil => simp [sum]
  | cons a l ih =>
    simp only [sum,List.map_cons,List.sum_cons,Int.mul_add] at *
    rw [ih]
private theorem compareSum (l : List (Fin n)) (f g : Vec n)
    (h : ∀ i ∈ l, f i ≤ g i) : sum l f ≤ sum l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    exact Int.add_le_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem lap_sub_scaled (l : List (Fin n)) (W : Weights n) (x y : Vec n) (c : Int) (i : Fin n) :
    lap l W (fun j => y j - c*x j) i = lap l W y i - c * lap l W x i := by
  unfold lap
  rw [← scale, ← minus]
  congr 1
  funext j
  rw [show y i - c*x i - (y j - c*x j) = y i - y j - c*(x i-x j) by rw [Int.mul_sub]; omega,
      Int.mul_sub, Int.mul_left_comm (W i j) c]

private theorem scalar (x y c d u v B : Int) (hd : 0 < d) (hv : v = c*(d*x))
    (hB : d*B ≤ (d*y-v)*(d*y-v)) :
    ((y-c*x)*(v-c*u) + c*c*(x*(d*x-u))) - c*(x*v-y*u) ≤ y*(d*y-v)-B := by
  subst v
  have h : B ≤ d*((y-c*x)*(y-c*x)) := by
    apply Int.le_of_mul_le_mul_left _ hd
    apply Int.le_trans hB
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at h ⊢
  omega

/-- Local reverse Cauchy inequalities for the slices imply a global
one-positive-direction estimate. No spectral theorem is needed. -/
theorem transfer (l : List (Fin n)) (W : Weights n) (B : Vec n → Vec n)
    (nd : l.Nodup) (sym : ∀ i j, W i j = W j i) (nonneg : ∀ i j, 0 ≤ W i j)
    (pos : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → 0 < W i j)
    (deg : ∀ i ∈ l, 0 < degree l W i)
    (decomp : ∀ y, sum l (B y) = sum l (fun i => y i * act l W y i))
    (slice : ∀ y i, i ∈ l → degree l W i * B y i ≤ act l W y i * act l W y i)
    (x : Vec n) (hx : sum l (fun i => degree l W i * x i) = 0) :
    sum l (fun i => x i * act l W x i) ≤ 0 := by
  obtain ⟨y,c,hc,hy⟩ := solve l W _ nd (fun i _ j _ => sym i j) pos hx
  let z : Vec n := fun i => y i - c*x i
  have h := compareSum l
    (fun i => (z i * lap l W z i + c*c*(x i * act l W x i)) -
      c*(x i * lap l W y i - y i * lap l W x i))
    (fun i => y i * act l W y i - B y i) (by
      intro i hi
      dsimp only [z]
      rw [lap_sub_scaled]
      exact scalar _ _ _ _ _ _ _ (deg i hi) (hy i hi) (slice y i hi))
  rw [minus, plus, scale, scale, minus, energy_symm l W x y sym,
      minus l (fun i => y i * act l W y i), decomp y] at h
  have he := energy_nonneg l W z sym nonneg
  simp only [Int.sub_self,Int.mul_zero,Int.sub_zero] at h
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hc hc)
  rw [Int.mul_zero]
  omega
end Minc.Graph
