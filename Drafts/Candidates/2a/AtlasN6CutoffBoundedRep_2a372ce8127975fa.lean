import Q484.PositiveSection.BoundedAtlas
import Q484.PositiveSection.Compact
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Arch Q484.PositiveSection
open scoped CategoryTheory.MonObj
attribute [local instance] fieldPointTopology VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem Q484.PositiveSection.atlasN6CutoffBoundedRep {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n : ℕ}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {σ R : Type} [Fintype σ] [CommRing R] [Algebra K R]
    (q : MvPolynomial σ K →ₐ[K] R) (hq : Function.Surjective q)
    (f : specFamilySource K R ⟶ A.variety)
    (rep : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {T : Over (Spec (.of K))} [IsAffine T.left] (g : T ⟶ A.variety)
      (r : X → (Over.mk (fieldSpecMap K ℂ) ⟶ T)),
      @Continuous X (Over.mk (fieldSpecMap K ℂ) ⟶ T) inferInstance (fieldPointTopology ℂ T) r →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, ∃ z : Fin n → ℂ, ‖z‖ ≤ B ∧
        (exp (t.symm z)).toMul ≫ E.projection = r x ≫ g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ S : Set (boundedSpec q), ∀ x : S, ∃ z : Fin n → ℂ,
      ‖z‖ ≤ B ∧ (exp (t.symm z)).toMul ≫ E.projection = specFamily (boundedEval q x.val) ≫ f := by
  letI : CompactSpace (boundedSpec q) := boundedSpec_compact q hq
  letI : IsAffine (specFamilySource K R).left := by
    change IsAffine (Spec (.of R))
    infer_instance
  obtain ⟨B,hB,h⟩ := rep (X := boundedSpec q) (T := specFamilySource K R) f
    (fun x => specFamily (boundedEval q x))
    (specFamily_continuous (boundedEval q) (boundedEval_continuous q))
  exact ⟨B,hB,fun _ x => h x.val⟩
