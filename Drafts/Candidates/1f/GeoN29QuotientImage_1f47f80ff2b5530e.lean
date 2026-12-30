import Mathlib

open CategoryTheory
namespace Q484.Height.GeoN29

theorem quotientImage {C : Type*} [Category C] {U S T Y : C}
    {A B G H W : Type} (f : S ⟶ T) (m : S ≅ Y) (n : T ≅ Y)
    (pt : (U ⟶ Y) → W) (r : A → G) (s : B → H) (q : A → B)
    (src : G → W) (dst : H → W) (β : W → W)
    (point : (U ⟶ S) → G) (lift : A → (U ⟶ S))
    (inj : Function.Injective point) (sur : Function.Surjective r)
    (source : ∀ z, point (lift z) = r z)
    (mark : ∀ P, pt (P ≫ m.hom) = src (point P))
    (targetImage : ∀ z, pt (lift z ≫ f ≫ n.hom) = dst (s (q z)))
    (matchD : ∀ z, dst (s (q z)) = β (src (r z))) :
    (∀ P : U ⟶ S, pt (P ≫ f ≫ n.hom) = β (pt (P ≫ m.hom))) ∧
    ∀ dst' : H → W, (∀ z, dst' (s (q z)) = β (src (r z))) →
      (∀ w ∈ Set.range (fun z => s (q z)), dst' w = dst w) ∧
      ∀ z, pt (lift z ≫ f ≫ n.hom) = dst' (s (q z)) := by
  constructor
  · intro P
    obtain ⟨z, hz⟩ := sur (point P)
    have hP : lift z = P := inj ((source z).trans hz)
    rw [← hP, targetImage, matchD, mark, source]
  · intro dst' other
    constructor
    · rintro _ ⟨z, rfl⟩
      exact (other z).trans (matchD z).symm
    · intro z
      exact (targetImage z).trans ((matchD z).trans (other z).symm)

end Q484.Height.GeoN29
