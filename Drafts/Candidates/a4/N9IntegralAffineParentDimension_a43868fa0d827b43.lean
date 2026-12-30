import Mathlib
import N9AwayDimensionLower

open AlgebraicGeometry CategoryTheory
open TopologicalSpace Topology

theorem Q484.Local.n9IntegralAffineParentDimension :
∀ (K : Type) [Field K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (π : Quiver.Hom X (Spec (CommRingCat.of K))) [LocallyOfFiniteType π]
    (V : X.Opens) (hV : IsAffineOpen V) (x : ↥V),
    topologicalKrullDim X = topologicalKrullDim ↥V ∧
    topologicalKrullDim X = ringKrullDim ↥(X.presheaf.obj (Opposite.op V)) := by
  intro K _ X _ π _ V hV x
  have affineDim (U : X.Opens) (hU : IsAffineOpen U) :
      topologicalKrullDim ↥U = ringKrullDim Γ(X, U) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change topologicalKrullDim ↥U = topologicalKrullDim (Spec Γ(X, U))
    exact IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph
  have localBound (U : X.Opens) (hU : IsAffineOpen U) (z : ↥U) :
      topologicalKrullDim ↥U ≤ topologicalKrullDim ↥V := by
    let A := Γ(X, U)
    let _ : IsDomain A := @AlgebraicGeometry.IsIntegral.component_integral X _ U ⟨z⟩
    have htop : U ≤ π ⁻¹ᵁ ⊤ := by simp
    let g := (π.appLE ⊤ U htop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
    letI : Algebra K A := g.toAlgebra
    have hft : g.FiniteType :=
      (π.finiteType_appLE (isAffineOpen_top _) hU htop).comp
        (RingHom.FiniteType.of_surjective _
          (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.surjective)
    let _ : Algebra.FiniteType K A := hft
    obtain ⟨y, hyU, hyV⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen
      ⟨z.val, z.property⟩ ⟨x.val, x.property⟩
    obtain ⟨p, rfl⟩ := (show y ∈ Set.range hU.fromSpec by rw [hU.range_fromSpec]; exact hyU)
    obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A)).exists_subset_of_mem_open
        (show p ∈ hU.fromSpec ⁻¹' (V : Set X) from hyV) (V.isOpen.preimage hU.fromSpec.continuous)
    let l := PrimeSpectrum.comap (algebraMap A (Localization.Away f))
    have hl : IsOpenEmbedding l := PrimeSpectrum.localization_away_isOpenEmbedding _ f
    have hmem (q : PrimeSpectrum (Localization.Away f)) : hU.fromSpec (l q) ∈ V := by
      apply hsub
      change l q ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A))
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
      exact ⟨q, rfl⟩
    have hind := (hU.fromSpec.isOpenEmbedding.comp hl).isEmbedding.isInducing.codRestrict
      (s := (V : Set X)) hmem
    rw [affineDim U hU]
    have hprime : (p : PrimeSpectrum A).asIdeal.IsPrime := (p : PrimeSpectrum A).isPrime
    have hbound := @Q484.Local.n9AwayDimensionLower K A _ _ _ _ _
      (p : PrimeSpectrum A).asIdeal hprime f hf
    refine hbound.trans ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim
      (Localization.Away f)).symm.le.trans ?_)
    exact hind.topologicalKrullDim_le
  have h : topologicalKrullDim X ≤ topologicalKrullDim ↥V := by
    rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun Z => ?_
    obtain ⟨z, hz⟩ := Z.2.nonempty
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
    have hi := U.isOpen.isOpenEmbedding_subtypeVal
    let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding _ hi
    let B : {C : IrreducibleCloseds X | ((Subtype.val : ↥U → X) ⁻¹' (C : Set X)).Nonempty} :=
      ⟨Z, ⟨⟨z, hzU⟩, hz⟩⟩
    have he : IrreducibleCloseds.map _ hi.continuous (e.symm B) = Z :=
      congrArg Subtype.val (e.apply_symm_apply B)
    rw [← he, hi.coheight_map]
    exact (Order.coheight_le_krullDim (e.symm B)).trans (localBound U hU ⟨z, hzU⟩)
  have eq := h.antisymm (topologicalKrullDim_subspace_le X V)
  exact ⟨eq, eq.trans (affineDim V hV)⟩
