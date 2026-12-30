import Q484.Smooth.Ideal

namespace Q484.Quant
open Q484.Smooth NumberField
open scoped NumberField

theorem ft10WeightedIntegral {F A U V : Type} [Field F] [NumberField F]
    (s : Finset A) (G : Ideal (𝓞 F)) (d T p : ℕ)
    (weight : A → 𝓞 F) (x : A → Fin T → F) (X : A → U × V → F)
    (z : A → Fin p → U × V)
    (hne : (Ideal.span {(d : 𝓞 F)}) ^ T * G ^ p ≠ ⊥)
    (hclear : ∀ a ∈ s, IdealClears ((Ideal.span {(d : 𝓞 F)}) ^ T * G ^ p)
      ((∏ j, x a j) * ∏ j, X a (z a j))) :
    let D := (Ideal.span {(d : 𝓞 F)}) ^ T * G ^ p
    let Y := fun a => (∏ j, x a j) * ∏ j, X a (z a j)
    D ≠ ⊥ ∧ IdealClears D (∑ a ∈ s, algebraMap (𝓞 F) F (weight a) * Y a) := by
  intro D Y
  refine ⟨hne, IdealClears.sum ?_⟩
  intro a ha b hb
  obtain ⟨r, hr⟩ := hclear a ha b hb
  refine ⟨weight a * r, ?_⟩
  rw [map_mul, ← hr]
  dsimp only [Y]
  ac_rfl

end Q484.Quant
