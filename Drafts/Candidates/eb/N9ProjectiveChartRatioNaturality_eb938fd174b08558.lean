import Mathlib
import Q484.Projection.ProjectiveChartEquiv

open CategoryTheory AlgebraicGeometry HomogeneousLocalization Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false in
theorem Q484.Local.n9ProjectiveChartRatioNaturality :
open CategoryTheory AlgebraicGeometry HomogeneousLocalization Q484.Projection.ProjectiveChart in
∀ (I : Type) {K L : Type} [Field K] [Field L],
    letI := MvPolynomial.weightedGradedAlgebra K (1 : I → ℕ)
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    ∀ (g : GradedRingHom (grading I K) (grading I L))
      (hX : ∀ i : I, g (MvPolynomial.X i) = MvPolynomial.X i)
      (h : HomogeneousIdeal.irrelevant (grading I L) ≤
          (HomogeneousIdeal.irrelevant (grading I K)).map g)
      (i : I) (j : {j : I // j ≠ i})
      (hi : U L i ≤ Proj.map g h ⁻¹ᵁ U K i),
      ((Proj.map g h).appLE (U K i) (U L i) hi).hom
        (chartEquiv K i (MvPolynomial.X j)) = chartEquiv L i (MvPolynomial.X j) := by
  intro I K L _ _
  letI := MvPolynomial.weightedGradedAlgebra K (1 : I → ℕ)
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  intro g hX h i j hi
  rw [chartEquiv_X, chartEquiv_X]
  have transport (y z : MvPolynomial I L)
      (hy : y ∈ grading I L 1) (hz : z ∈ grading I L (1 • (1 : ℕ)))
      (hu : Proj.basicOpen (grading I L) y ≤ Proj.map g h ⁻¹ᵁ U K i)
      (ey : y = MvPolynomial.X i) (ez : z = MvPolynomial.X j.val)
      (e : ((Proj.map g h).appLE (U K i) (Proj.basicOpen (grading I L) y) hu).hom
        (sectionEquiv K i (ratio K i j.val)) =
        (Proj.awayToSection (grading I L) y).hom (Away.mk (grading I L) hy 1 z hz)) :
      ((Proj.map g h).appLE (U K i) (U L i) hi).hom
        (sectionEquiv K i (ratio K i j.val)) = sectionEquiv L i (ratio L i j.val) := by
    subst y
    subst z
    exact e
  have e := congrArg (fun f => CommRingCat.Hom.hom f (ratio K i j.val))
    (Proj.awayToSection_comp_appLE g h (degree_X K i))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    ratio, Away.map_mk] at e
  exact transport (g (MvPolynomial.X i)) (g (MvPolynomial.X j.val)) (g.2 (degree_X K i)) (g.2 (by simpa using degree_X K j.val))
    le_rfl (hX i) (hX j.val) e
