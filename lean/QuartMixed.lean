import QuartPolar
import QuartScaled
import GridBound

namespace Minc.Path
open Grid Stable
variable {n : Nat}

private theorem cover_mul (x b s : Int) (hs : 0 < s) (h : bounded b x) :
    bounded (s*b) (s*x) := by
  unfold bounded
  rw [← Int.mul_neg]
  exact ⟨Int.mul_le_mul_of_nonneg_left h.1 (Int.le_of_lt hs),
    Int.mul_le_mul_of_nonneg_left h.2 (Int.le_of_lt hs)⟩

private theorem corner_bound (F : (Fin n → Int) → Int)
    (add : ∀ x y, F (fun i => x i + y i) = F x + F y)
    (sub : ∀ x y, F (fun i => x i - y i) = F x - F y)
    (v : Fin 4 → Fin n → Int) (b : Int) (h : ∀ i, bounded b (F (v i))) (a c d : Bool) :
    bounded (4*b) (F (corner (v 0) (v 1) (v 2) (v 3) a c d)) := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  unfold bounded at *
  unfold corner
  cases a <;> cases c <;> cases d <;>
    simp only [corner,Bool.false_eq_true,if_true,if_false,add,sub] <;> omega

private theorem diag_scalar (P K a E x y : Int) (hp : 0 < P) (hk : 0 < K)
    (he : 0 < E) (lo : P ≤ 2*a)
    (hx : bounded (4*(K*P*E)) x) (hy : bounded (4*(4*(K*P*E*E))) y) :
    bounded (a*(100*K*E)) x ∧ bounded (a*(100*K*E)^2) y := by
  have t := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt (Int.mul_pos hk he))
  have u := Int.mul_le_mul_of_nonneg_right (show 1 ≤ K by omega)
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos hk (show 0 < a by omega)) he))
  rw [show K*E*P = K*P*E by ac_rfl, show K*E*(2*a) = 2*(K*a*E) by ac_rfl] at t
  rw [Int.one_mul] at u
  have p := Int.mul_pos (Int.mul_pos hk hp) he
  have high : 16*(K*P*E) ≤ 10000*(K*(K*a*E)) := by omega
  have q := Int.mul_le_mul_of_nonneg_right high (Int.le_of_lt he)
  rw [Int.mul_assoc 16, Int.mul_assoc 10000] at q
  rw [show a*(100*K*E) = 100*(K*a*E) by ac_rfl,
    show a*(100*K*E)^2 = 10000*(K*(K*a*E)*E) by
      rw [show (10000:Int) = 100*100 by rfl]
      simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
      ac_rfl]
  unfold bounded at *
  rw [Int.mul_assoc K P E] at t p high q hx
  rw [Int.mul_assoc K P E] at hy
  omega

private theorem quart_normalized (A : Matrix n) (rs cs : List (Fin n))
    (hc : cs.Nodup) (len : cs.length = rs.length + 4)
    (r s : Fin n) (hr : r ∉ rs) (hs : s ∉ r::rs) (y : Fin n → Int) (hy : ∀ j, 0 ≤ y j)
    (P K E : Int) (v : Fin 4 → Fin n → Int)
    (hp : 0 < P) (hk : 0 < K) (he : 0 < E)
    (lo : P ≤ 2*quart A rs cs y y y y) (hi : quart A rs cs y y y y ≤ 2*P)
    (first : ∀ i, bounded (K*P*E) (quart A rs cs y y y (v i)))
    (second : ∀ i j, bounded (K*P*E*E) (quart A rs cs y y (v i) (v j))) :
    bounded (10^20*K^4*P*E^4) (quart A rs cs (v 0) (v 1) (v 2) (v 3)) := by
  let Q := quart A rs cs
  let a := Q y y y y
  have ha : 0 < a := by unfold a Q; omega
  have scale : 0 < 100*K*E := Int.mul_pos (Int.mul_pos (by decide) hk) he
  have cap : 100000*a*(10*(100*K*E))^4 ≤ 10^20*K^4*P*E^4 := by
    have pow : (10*(100*K*E))^4 = 10^12*(K^4*E^4) := by
      rw [show (10:Int)^12 = (10*100)^4 by decide]
      simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
      ac_rfl
    rw [pow, show 100000*a*(10^12*(K^4*E^4)) = (100000*10^12*a)*(K^4*E^4) by ac_rfl,
      show 10^20*K^4*P*E^4 = (10^20*P)*(K^4*E^4) by ac_rfl]
    apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt
      (Int.mul_pos (Int.pow_pos hk) (Int.pow_pos he)))
    change a ≤ 2*P at hi
    rw [show (100000:Int)*10^12 = 100000000000000000 by decide,
      show (10:Int)^20 = 100000000000000000000 by decide]
    omega
  have corner_all (b c d : Bool) :
      bounded (10^20*K^4*P*E^4) (quartDiag A rs cs (corner (v 0) (v 1) (v 2) (v 3) b c d)) := by
    let t := corner (v 0) (v 1) (v 2) (v 3) b c d
    have f := corner_bound (Q y y y) (fun i j => quart_add₄ A rs cs y y y i j hc)
      (fun i j => quart_sub₄ A rs cs y y y i j hc) v _ first b c d
    have g (i) := corner_bound (Q y y (v i))
      (fun j k => quart_add₄ A rs cs y y (v i) j k hc)
      (fun j k => quart_sub₄ A rs cs y y (v i) j k hc) v _ (second i) b c d
    have l := corner_bound (fun j => Q y y j t)
      (fun i j => quart_add₃ A rs cs y y i j t hc)
      (fun i j => quart_sub₃ A rs cs y y i j t hc) v _ g b c d
    obtain ⟨p,q⟩ := diag_scalar P K a E _ _ hp hk he lo f l
    have diag := quart_diagonal A rs cs hc len r s hr hs y t hy (100*K*E) scale ha p q
    change -(10000*a*(10*(100*K*E))^4) ≤ Q t t t t ∧ Q t t t t ≤ 100000*a*(10*(100*K*E))^4 at diag
    have pos := Int.mul_pos ha (Int.pow_pos (Int.mul_pos (show (0:Int) < 10 by decide) scale) (m := 4))
    rw [Int.mul_assoc 10000, Int.mul_assoc 100000] at diag
    rw [Int.mul_assoc 100000] at cap
    change -(10^20*K^4*P*E^4) ≤ Q t t t t ∧ Q t t t t ≤ 10^20*K^4*P*E^4
    omega
  have mixed := quart_polar A rs cs hc (v 0) (v 1) (v 2) (v 3) _ corner_all
  unfold bounded
  omega

/-- Equalize the four direction scales using their complementary
products. This uses no division, including in the polarization step. -/
theorem quart_mixed (A : Matrix n) (rs cs : List (Fin n))
    (hc : cs.Nodup) (len : cs.length = rs.length + 4)
    (r s : Fin n) (hr : r ∉ rs) (hs : s ∉ r::rs) (y : Fin n → Int) (hy : ∀ j, 0 ≤ y j)
    (P c K : Int) (x : Fin 4 → Fin n → Int) (e : Fin 4 → Int)
    (hp : 0 < P) (_pc : 0 < c) (hk : 0 < K) (he : ∀ i, 0 < e i) :
    let Q := quart A rs cs
    P ≤ 2*Q y y y y → Q y y y y ≤ 2*P →
    (∀ i, bounded (K*P*e i) (c*Q y y y (x i))) →
    (∀ i j, bounded (K*P*e i*e j) (c*c*Q y y (x i) (x j))) →
    bounded (10^20*K^4*P*e 0*e 1*e 2*e 3) (c^4*Q (x 0) (x 1) (x 2) (x 3)) := by
  intro Q lo hi first second
  let E := e 0 * e 1 * e 2 * e 3
  let m : Fin 4 → Int := fun i =>
    if i = 0 then e 1*e 2*e 3 else if i = 1 then e 0*e 2*e 3
    else if i = 2 then e 0*e 1*e 3 else e 0*e 1*e 2
  let v : Fin 4 → Fin n → Int := fun i j => (m i*c)*x i j
  have pe : 0 < E := Int.mul_pos (Int.mul_pos (Int.mul_pos (he _) (he _)) (he _)) (he _)
  have pm (i : Fin 4) : 0 < m i := by
    unfold m
    split <;> repeat' first | split | apply Int.mul_pos | exact he _
  have me (i : Fin 4) : m i * e i = E := by
    have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases' with rfl | rfl | rfl | rfl <;> simp [m,E] <;> ac_rfl
  have f (i : Fin 4) : bounded (K*P*E) (Q y y y (v i)) := by
    have h := cover_mul _ _ _ (pm i) (first i)
    unfold Q v
    rw [quart_scale₄ A rs cs _ _ _ _ _ hc,Int.mul_assoc (m i) c,
      ← me i,Int.mul_left_comm (K*P) (m i)]
    exact h
  have g (i j : Fin 4) : bounded (K*P*E*E) (Q y y (v i) (v j)) := by
    have h := cover_mul _ _ _ (Int.mul_pos (pm i) (pm j)) (second i j)
    have eq : K*P*E*E = m i*m j*(K*P*e i*e j) := by
      calc
        _ = K*P*(m i*e i)*(m j*e j) := by rw [me,me]
        _ = _ := by ac_rfl
    unfold Q v
    rw [quart_scale₃ A rs cs _ _ _ _ _ hc,quart_scale₄ A rs cs _ _ _ _ _ hc,eq,
      show ∀ t : Int, m i*c*(m j*c*t) = m i*m j*(c*c*t) by intro t; ac_rfl]
    exact h
  have h := quart_normalized A rs cs hc len r s hr hs y hy P K E v hp hk pe lo hi f g
  unfold v at h
  rw [quart_homogeneous A rs cs _ _ _ _ _ _ _ _ hc] at h
  have eq : m 0*c*(m 1*c)*(m 2*c)*(m 3*c) = E^3*c^4 := by
    simp [m,E,Int.pow_succ,Int.pow_zero]
    ac_rfl
  have rhs : 10^20*K^4*P*E^4 = E^3*(10^20*K^4*P*e 0*e 1*e 2*e 3) := by
    rw [Int.pow_succ E 3]
    unfold E
    ac_rfl
  unfold bounded at h ⊢
  unfold Q
  rw [eq,rhs,Int.mul_assoc (E^3) (c^4),← Int.mul_neg] at h
  exact ⟨Int.le_of_mul_le_mul_left h.1 (Int.pow_pos pe),
    Int.le_of_mul_le_mul_left h.2 (Int.pow_pos pe)⟩

end Minc.Path
