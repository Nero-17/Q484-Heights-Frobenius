import Q484.PositiveSection.Algebraic
import Q484.PositiveSection.Compact
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Arch Q484.PositiveSection
open scoped CategoryTheory.MonObj
attribute [local instance] fieldPointTopology VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem Q484.PositiveSection.atlasN6CutoffRep {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n : ℕ}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : Over (Spec (.of K))} [IsAffine T.left] (f : T ⟶ A.variety)
    (r : X → (Over.mk (fieldSpecMap K ℂ) ⟶ T))
    (hr : @Continuous X (Over.mk (fieldSpecMap K ℂ) ⟶ T) inferInstance (fieldPointTopology T ℂ) r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, ∃ z : Fin n → ℂ, ‖z‖ ≤ B ∧
      (exp (t.symm z)).toMul ≫ E.projection = r x ≫ f := by
  letI := E.ambientT2Space ℂ
  letI := E.ambientLocallyCompactSpace (L := ℂ)
  obtain ⟨b,hb⟩ := Q484.Projection.affineLift E f
  obtain ⟨J,hJ,D,l,hD,cover,hl,he⟩ := hexp.compactLift onto C good t.symm
    (fun x => Additive.ofMul (r x ≫ b)) ((fieldPoint_map_continuous ℂ b).comp hr)
  obtain ⟨B,hB,hbound⟩ := Q484.PositiveSection.compact_bounds D hD l hl
  refine ⟨B,hB,fun x => ?_⟩
  obtain ⟨j,hj⟩ := cover x
  refine ⟨fun i => l j i x, (pi_norm_le_iff_of_nonneg hB).mpr (fun i => hbound j i x hj), ?_⟩
  rw [he j x hj]
  change (r x ≫ b) ≫ E.projection = r x ≫ f
  rw [Category.assoc, hb]
