import Mathlib

open CategoryTheory AlgebraicGeometry

theorem Q484.Local.n9ZeroSchemeStalkKernel :
    ∀ {Z R : Scheme.{0}} (t : Z ⟶ R) [IsClosedImmersion t] (z : Z)
      (U : R.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (t ⁻¹ᵁ U))
      (hz : z ∈ t ⁻¹ᵁ U) (a : Γ(R, U))
      (hker : RingHom.ker (t.app U).hom = Ideal.span ({a} : Set Γ(R, U)))
      (hmap : Submonoid.map (t.app U).hom
        (hU.primeIdealOf ⟨t z, hz⟩).asIdeal.primeCompl =
          (hV.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl),
      RingHom.ker (t.stalkMap z).hom =
        Ideal.span ({R.presheaf.germ U (t z) hz a} : Set ↥(R.presheaf.stalk (t z))) := by
  intro Z R t _ z U hU hV hz a hker hmap
  letI := R.presheaf.algebra_section_stalk (⟨t z, hz⟩ : U)
  letI := Z.presheaf.algebra_section_stalk (⟨z, hz⟩ : t ⁻¹ᵁ U)
  letI := hU.isLocalization_stalk ⟨t z, hz⟩
  letI := hV.isLocalization_stalk ⟨z, hz⟩
  let M := (hU.primeIdealOf ⟨t z, hz⟩).asIdeal.primeCompl
  have heq : (t.stalkMap z).hom =
      (IsLocalization.map (M := M) (T := (hV.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl) ↥(Z.presheaf.stalk z) (t.app U).hom
        (hmap.symm ▸ M.le_comap_map) :
          ↥(R.presheaf.stalk (t z)) →+* ↥(Z.presheaf.stalk z)) := by
    apply IsLocalization.ringHom_ext M
    ext b
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.map_eq]
    exact t.germ_stalkMap_apply U z hz b
  rw [heq, IsLocalization.ker_map (S := ↥(R.presheaf.stalk (t z)))
    ↥(Z.presheaf.stalk z) (t.app U).hom hmap, hker, Ideal.map_span, Set.image_singleton]
  <;> rfl
