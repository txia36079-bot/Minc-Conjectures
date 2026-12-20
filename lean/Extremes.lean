import Mixed
import CutSign
import ShortCycle
import Opposite
import TiltSwap
namespace Minc
variable {n k q : Nat} {A : Matrix n} {u i : Fin n}

def Arc (A : Matrix n) (k : Nat) (u s : Fin n) : Prop :=
  k * per A ≤ k * overlapNum A s u + 2 * per A

theorem LocalMinimum.semicomplete (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (u s : Fin n) : Arc A k u s ∨ Arc A k s u := by
  by_cases e : u = s
  · subst s
    have h : overlapNum A u u = per A := (laplace_row A u).symm
    left; unfold Arc; rw [h]; omega
  have h := overlap_lower_sum A u s hm hq e
  rw [Nat.mul_add] at h
  unfold Arc
  omega

private theorem amplify {x y p t : Nat} (hk : 2 ≤ k)
    (hx : p ≤ k*x) (hy : k*y ≤ p)
    (h : x*k + p ≤ t + y*k + 2*x) :
    k*p + (k-2)*(k*x-p) ≤ k*t + 2*p := by
  have h1 := Nat.mul_le_mul_left k h
  have h2 := Nat.mul_le_mul_left k hy
  have h3 : (k-2)*(k*x-p) + 2*(k*x-p) = k*(k*x-p) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hk]
  rw [Nat.mul_sub k (k*x) p] at h3
  have h4 := Nat.mul_le_mul_left k hx
  rw [Nat.mul_comm x k, Nat.mul_comm y k, Nat.mul_add, Nat.mul_add k (t + _), Nat.mul_add k t, Nat.mul_left_comm k 2 x] at h1
  omega

theorem LocalMinimum.high_end (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 2 ≤ k) (hi : 0 < A u i) (h : per A < k * minor A [u] [i]) :
    ∃ s, s ≠ u ∧ k*per A + (k-2)*(k*minor A [u] [i]-per A) ≤
      k*overlapNum A u s + 2*per A := by
  obtain ⟨s,_,hs⟩ := opposite_below A hm.1 u i hi h
  have e : s ≠ u := by intro eq; subst s; omega
  exact ⟨s,e,amplify hk (Nat.le_of_lt h) (Nat.le_of_lt hs)
    (averaged_swap A u s i hm hq e.symm hi)⟩

theorem LocalMinimum.low_end (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 2 ≤ k) (hi : 0 < A u i) (h : k * minor A [u] [i] < per A) :
    ∃ s, s ≠ u ∧ k*per A + k*(per A-k*minor A [u] [i]) ≤
      k*overlapNum A s u + 2*per A := by
  obtain ⟨s,p,hs⟩ := opposite_above A hm.1 u i hi h
  have e : s ≠ u := by intro eq; subst s; omega
  refine ⟨s,e,?_⟩
  have v := averaged_swap A s u i hm hq e p
  rw [Nat.mul_comm _ k,Nat.mul_comm _ k] at v
  have w := Nat.mul_le_mul_left k v
  simp only [Nat.mul_add, Nat.mul_left_comm k 2] at w
  have aux := Nat.mul_le_mul_left (k-2) (Nat.le_of_lt hs)
  rw [Nat.sub_mul, Nat.sub_mul] at aux
  have le := Nat.mul_le_mul_right (per A) hk
  have le' := Nat.mul_le_mul_left k (Nat.le_of_lt h)
  rw [Nat.mul_sub]
  have le2 := Nat.mul_le_mul_right (k*minor A [s] [i]) hk
  omega

theorem LocalMinimum.outgoing (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 2 ≤ k) (p : Fin n → Bool) (hp : ∃ i, p i = true) (hn : ∃ i, p i = false) :
    ∃ u s, p u = true ∧ p s = false ∧ Arc A k u s := by
  let S := (List.finRange n).filter p
  let T := (List.finRange n).filter (fun i => !p i)
  have part : (S ++ T).Perm (List.finRange n) := List.filter_append_perm p _
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hn
  have hx' : x ∈ S := by simp [S,Laplace.member,hx]
  have hy' : y ∈ T := by simp [T,Laplace.member,hy]
  obtain ⟨u,hu,s,hs,i,hi,hj⟩ := hm.mixed hq hk part
    (by intro e; simp [e] at hx') (by intro e; simp [e] at hy')
  obtain ⟨j,v,w,hv,hw,_,pw,lo,up⟩ := cut_sign A hm.1 S T part ⟨i,u,s,hu,hs,hi,hj⟩
  have hv' := (List.mem_filter.mp hv).2
  have hw' : p w = false := by simpa using (List.mem_filter.mp hw).2
  have ne : w ≠ v := by intro eq; subst w; simp [hv'] at hw'
  have h := amplify hk up lo (averaged_swap A w v j hm hq ne pw)
  exact ⟨v,w,hv',hw',Nat.le_trans (Nat.le_add_right _ _) h⟩

theorem LocalMinimum.short_cross (hm : LocalMinimum A k q) (hq : q*2 ≤ k)
    (hk : 2 ≤ k) (p : Fin n → Bool) (hp : ∃ i, p i = true) (hn : ∃ i, p i = false) :
    ∃ u s, p u = true ∧ p s = false ∧ Digraph.Two (Arc A k) u s ∧ Digraph.Two (Arc A k) s u :=
  Digraph.short_cycle _ (fun u s _ => hm.semicomplete hq u s) (hm.outgoing hq hk) p hp hn
end Minc
