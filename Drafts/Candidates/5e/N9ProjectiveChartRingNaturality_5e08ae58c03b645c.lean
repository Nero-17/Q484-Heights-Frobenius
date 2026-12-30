import N9SpecGradedCoefficient
import N9ProjCoefficientIrrelevant
import N9ProjCoefficientProjection
import N9ProjectiveChartRatioNaturality

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ProjectiveChartRingNaturality :
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart in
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
      ∀ i : I,
        (((Proj.map g h).appLE (U K i) (U L i) (hU i).ge).hom).comp
          (chartEquiv K i).toRingHom =
        (chartEquiv L i).toRingHom.comp
          (MvPolynomial.map (Spec.preimage s).hom : poly K i →+* poly L i) := by
  intro I K L _ _ s
  letI := MvPolynomial.weightedGradedAlgebra K (1 : I → ℕ)
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  obtain ⟨g, hg, _, hX, hC⟩ := Q484.Local.n9SpecGradedCoefficient I s
  obtain ⟨h, hU, _⟩ := Q484.Local.n9ProjCoefficientIrrelevant I g hX
  obtain ⟨hc, hp⟩ := Q484.Local.n9ProjCoefficientProjection I s g hC h
  refine ⟨g, h, hU, hg, hp, ?_⟩
  intro i
  apply MvPolynomial.ringHom_ext
  · intro a
    change ((Proj.map g h).appLE (U K i) (U L i) (hU i).ge).hom
      (chartEquiv K i (MvPolynomial.C a)) = chartEquiv L i
        (MvPolynomial.map (Spec.preimage s).hom (MvPolynomial.C a))
    rw [MvPolynomial.map_C, chartEquiv_C, chartEquiv_C]
    have transport (y : MvPolynomial I L)
        (hu : Proj.basicOpen (grading I L) y ≤ Proj.map g h ⁻¹ᵁ U K i)
        (ey : y = MvPolynomial.X i)
        (e : ((Proj.map g h).appLE (U K i) (Proj.basicOpen (grading I L) y) hu).hom
          (sectionEquiv K i (scalar K i a)) =
          (Proj.awayToSection (grading I L) y).hom
            (fromZeroRingHom (grading I L) (Submonoid.powers y)
              (constants I L ((Spec.preimage s).hom a)))) :
        ((Proj.map g h).appLE (U K i) (U L i) (hU i).ge).hom
          (sectionEquiv K i (scalar K i a)) =
            sectionEquiv L i (scalar L i ((Spec.preimage s).hom a)) := by
      subst y
      exact e
    have e := congrArg (fun f => CommRingCat.Hom.hom f (scalar K i a))
      (Proj.awayToSection_comp_appLE g h (degree_X K i))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      scalar, hc] at e
    exact transport (g (MvPolynomial.X i)) le_rfl (hX i) e
  · intro j
    simp only [RingHom.comp_apply, MvPolynomial.map_X]
    exact Q484.Local.n9ProjectiveChartRatioNaturality I g hX h i j (hU i).ge
