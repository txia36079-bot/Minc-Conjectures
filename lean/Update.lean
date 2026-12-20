import Model
namespace Minc.Update
variable {n : Nat} {A B : Matrix n}
theorem same (rs cs : List (Fin n)) (h : ∀ r ∈ rs, B r = A r) :
    expand B rs cs = expand A rs cs := by
  induction rs generalizing cs with
  | nil => rfl
  | cons r rs ih =>
    simp only [expand, h r (by simp)]
    have ht : ∀ s ∈ rs, B s = A s := fun s hs => h s (by simp [hs])
    simp only [ih _ ht]

def mass (cs : List (Fin n)) (f : Fin n → Nat) (i : Fin n) :=
  if i ∈ cs then f i else 0
theorem move_sum (cs : List (Fin n)) (x y f : Fin n → Nat) (i j : Fin n)
    (hc : cs.Nodup)
    (h : ∀ c, y c + (if c = i then 1 else 0) = x c + (if c = j then 1 else 0)) :
    (cs.map fun c => y c * f c).sum + mass cs f i =
    (cs.map fun c => x c * f c).sum + mass cs f j := by
  induction cs with
  | nil => simp [mass]
  | cons a cs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hc
    have aux (r : Fin n) : mass (a::cs) f r =
        (if a = r then 1 else 0) * f a + mass cs f r := by
      by_cases e : a = r
      · subst r; simp [mass,ha]
      · simp [mass,e,Ne.symm e]
    have e := congrArg (fun v => v * f a) (h a)
    simp only [Nat.add_mul] at e
    have t := ih ht
    rw [aux,aux,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    omega
end Minc.Update
