import Std
namespace Minc

/-- At most two changes of deleted rows suffice. -/
theorem pair_path {ι : Type} (S : ι → Prop) (F G J : ι → ι → Prop)
    (gs : ∀ a b, G a b → G b a) (js : ∀ a b, J a b → J b a)
    (first : ∀ a b c, S a → S b → S c → a ≠ b → c ≠ b → F a b → G c b)
    (second : ∀ a b c, S a → S b → S c → a ≠ b → c ≠ b → G a b → J c b)
    {a b c d : ι} (ha : S a) (hb : S b) (hc : S c) (hd : S d)
    (ab : a ≠ b) (cd : c ≠ d) (start : F a b) : J c d := by
  by_cases cb : c = b
  · subst c
    exact js d b (second a b d ha hb hd ab cd.symm (first a b a ha hb ha ab ab start))
  exact js d c (second b c d hb hc hd (Ne.symm cb) cd.symm
    (gs c b (first a b c ha hb hc ab cb start)))
end Minc
