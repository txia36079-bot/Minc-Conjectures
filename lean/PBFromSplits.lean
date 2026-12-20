import PBRoots
import PBSplit
import PBConvert

namespace Minc.PB

theorem representation_of_splits
    (splits : ∀ P : Polynomial ℂ, P.Splits (RingHom.id ℂ)) : Representation := by
  intro m F s hf x hx
  obtain ⟨ps,v,coeff,ev⟩ := split_factors (gen m F) (splits _)
    (gen_roots m F s hf) x hx
  obtain ⟨Z,hz,c,e⟩ := convert_factors hf x hx ps coeff ev
  exact ⟨ps,Z,v,hz,c,e⟩

end Minc.PB
