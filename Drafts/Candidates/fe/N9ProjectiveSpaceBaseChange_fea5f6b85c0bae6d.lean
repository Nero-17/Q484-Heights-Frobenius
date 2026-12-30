import Q484.Projection.ProjectiveChartConstants
import N9ProjectiveChartRingNaturality
import N9ProjectiveChartPolynomialBaseChange

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart in
theorem Q484.Local.n9ProjectiveSpaceBaseChange :
∀ (I : Type) {K L : Type} [Field K] [Field L]
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)),
    letI := MvPolynomial.weightedGradedAlgebra K (1 : I → ℕ)
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    ∃ (g : GradedRingHom (grading I K) (grading I L))
      (h : HomogeneousIdeal.irrelevant (grading I L) ≤
        (HomogeneousIdeal.irrelevant (grading I K)).map g)
      (hU : ∀ i : I, Proj.map g h ⁻¹ᵁ U K i = U L i),
      g.toRingHom = MvPolynomial.map (Spec.preimage s).hom ∧
      Proj.map g h ≫ projection I K = projection I L ≫ s ∧
      IsPullback (Proj.map g h) (projection I L) (projection I K) s := by
  intro I K L _ _ s
  let := MvPolynomial.weightedGradedAlgebra K (1 : I → ℕ)
  let := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  obtain ⟨g,h,hU,hg,hpr,happ⟩ := Q484.Local.n9ProjectiveChartRingNaturality I s
  refine ⟨g,h,hU,hg,hpr,?_⟩
  let f := Proj.map g h
  refine Scheme.isPullback_of_openCover _ _ _ _
    ((space I K).openCoverOfIsOpenCover (U K) (cover I K)) fun i => ?_
  let a := f.appLE (U K i) (U L i) (hU i).ge
  let eK := Scheme.Spec.mapIso (chartEquiv K i).toCommRingCatIso.op
  let eL := Scheme.Spec.mapIso (chartEquiv L i).toCommRingCatIso.op
  have sq : IsPullback (Spec.map a)
      ((affine_U L i).isoSpec.inv ≫ (U L i).ι ≫ projection I L)
      ((affine_U K i).isoSpec.inv ≫ (U K i).ι ≫ projection I K) s := by
    refine (Q484.Local.n9ProjectiveChartPolynomialBaseChange i s).of_iso'
      eL eK (.refl _) (.refl _) ?_ ?_ ?_ (by simp)
    · change Spec.map (CommRingCat.ofHom (chartEquiv L i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (Spec.preimage s).hom : poly K i →+* poly L i)) =
        Spec.map a ≫ Spec.map (CommRingCat.ofHom (chartEquiv K i).toRingHom)
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (happ i).symm)
    · rw [Iso.refl_hom, Category.comp_id]; refine Eq.trans ?_ (chart_projection L i).symm
      exact (Spec.map_comp (CommRingCat.ofHom (MvPolynomial.C : L →+* poly L i))
        (CommRingCat.ofHom (chartEquiv L i).toRingHom)).symm
    · rw [Iso.refl_hom, Category.comp_id]; refine Eq.trans ?_ (chart_projection K i).symm
      exact (Spec.map_comp (CommRingCat.ofHom (MvPolynomial.C : K →+* poly K i))
        (CommRingCat.ofHom (chartEquiv K i).toRingHom)).symm
  let e := pullbackRestrictIsoRestrict f (U K i) ≪≫
    (space I L).isoOfEq (hU i) ≪≫ (affine_U L i).isoSpec
  refine sq.of_iso' e (affine_U K i).isoSpec (.refl _) (.refl _) ?_ ?_ (by simp) (by simp)
  · dsimp only [e, Iso.trans_hom, IsAffineOpen.isoSpec_hom, a]
    rw [Category.assoc, Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_appLE]
    simp_rw [← Category.assoc]
    congr 1
    rw [← cancel_mono (U K i).ι]
    simp [Scheme.Cover.pullbackHom]
    exact CategoryTheory.Limits.pullback.condition (f := f) (g := (U K i).ι)
  · simp [e]
    rfl
