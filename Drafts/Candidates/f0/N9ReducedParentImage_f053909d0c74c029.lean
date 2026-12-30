import Mathlib

open CategoryTheory AlgebraicGeometry

theorem Q484.Local.n9ReducedParentImage : open AlgebraicGeometry in
∀ (K : Type) [Field K] (B : Scheme.{0})
    (π : Quiver.Hom B (Spec (CommRingCat.of K))) [LocallyOfFiniteType π]
    (C : Set B) (hc : IsClosed C) (hi : IsIrreducible C),
    let f := B.fromSpecResidueField hi.genericPoint
    AlgebraicGeometry.IsReduced f.image ∧ AlgebraicGeometry.IsIntegral f.image ∧
    IsClosedImmersion f.imageι ∧ Set.range f.imageι = C ∧
    LocallyOfFiniteType (CategoryTheory.CategoryStruct.comp f.imageι π) := by
  intro K _ B π _ C hc hi f
  have hr : Set.range f.imageι = C := by
    rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
    unfold f
    rw [Scheme.range_fromSpecResidueField]
    exact hi.isGenericPoint_genericPoint hc
  have hirr : IrreducibleSpace f.image := by
    apply f.imageι.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
    exact isIrreducible_iff_irreducibleSpace.mp (hr.symm ▸ hi)
  have hred : AlgebraicGeometry.IsReduced f.image := by
    refine ⟨fun O => ⟨fun s hs => ?_⟩⟩
    refine f.image.IsSheaf.section_ext fun x hx => ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hxV, hVO⟩ :=
      (B.isBasis_affineOpens.of_isInducing f.imageι.isEmbedding.isInducing).exists_subset_of_mem_open hx O.isOpen
    obtain ⟨U, hU, rfl⟩ := hU
    let V := f.imageι ⁻¹ᵁ U
    have hle : V ≤ O := hVO
    refine ⟨V, hle, hxV, ?_⟩
    haveI : _root_.IsReduced Γ(f.image, V) :=
      isReduced_of_injective (f.toImage.app V).hom (f.toImage_app_injective ⟨U, hU⟩)
    rw [map_zero]
    exact (hs.map (f.image.presheaf.map (homOfLE hle).op).hom).eq_zero
  exact ⟨hred, (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨hirr, hred⟩,
    inferInstance, hr, inferInstance⟩
