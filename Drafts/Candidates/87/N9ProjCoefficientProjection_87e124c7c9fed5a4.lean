import Mathlib
import Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry HomogeneousLocalization Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
theorem Q484.Local.n9ProjCoefficientProjection :
open CategoryTheory AlgebraicGeometry HomogeneousLocalization Q484.Projection.ProjectiveChart in
∀ (I : Type) {K L : Type} [Field K] [Field L]
    (s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)),
    letI := MvPolynomial.weightedGradedAlgebra K (1 : I → ℕ)
    letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
    ∀ (g : GradedRingHom (grading I K) (grading I L))
      (hC : ∀ a : K, g (MvPolynomial.C a) = MvPolynomial.C ((Spec.preimage s).hom a))
      (h : HomogeneousIdeal.irrelevant (grading I L) ≤
        (HomogeneousIdeal.irrelevant (grading I K)).map g),
      (∀ (f : MvPolynomial I K) (a : K),
        Away.map g f (fromZeroRingHom (grading I K) (Submonoid.powers f) (constants I K a)) =
          fromZeroRingHom (grading I L) (Submonoid.powers (g f))
            (constants I L ((Spec.preimage s).hom a))) ∧
      Proj.map g h ≫ projection I K = projection I L ≫ s := by
  intro I K L _ _ s g hC h
  letI := MvPolynomial.weightedGradedAlgebra K (1 : I → ℕ)
  letI := MvPolynomial.weightedGradedAlgebra L (1 : I → ℕ)
  have hc (f : MvPolynomial I K) (a : K) :
      Away.map g f (fromZeroRingHom (grading I K) (Submonoid.powers f) (constants I K a)) =
        fromZeroRingHom (grading I L) (Submonoid.powers (g f))
          (constants I L ((Spec.preimage s).hom a)) := by
    apply HomogeneousLocalization.val_injective
    simp only [Away.map, fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
    congr 1
    · exact hC a
    · exact Subtype.ext (map_one g)
  refine ⟨hc, ?_⟩
  refine (Proj.mapAffineOpenCover g h).openCover.hom_ext _ _ fun t => ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f, projection,
    Category.assoc, Proj.awayι_comp_map_assoc g h t.1.2 _ t.2.2,
    Proj.awayι_toSpecZero_assoc]
  conv_rhs => rw [← Spec.map_preimage s]
  simp only [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => hc t.2 a))
