import Q484.Local.RelativeChartLift
import Q484.Mixed.UniformChart
import Q484.Readout.ChartKeep
import Q484.Local.ProjectiveDivisor
import Q484.Projection.VeroneseForms
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Q484.Main Q484.Local Q484.Mixed Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 5000000 in
theorem n9FixedCartierGridLift : open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Q484.Main Q484.Local Q484.Mixed Q484.Projection.ProjectiveChart in
open scoped CategoryTheory.MonObj Classical in
∀ {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {m : ℕ} (f : A.variety.left ⟶ space (Q484.Projection.Veronese.Coord (Fin m)) K)
    [IsClosedImmersion f] {D : Over (Spec (.of K))} (j : D ⟶ A.variety)
    (hc : EffectiveCartierImmersion j.left) (cut : HyperplaneCut f none j.left),
    Set.range j.left = (↑(f ⁻¹ᵁ U K none) : Set A.variety.left)ᶜ ∧
    ∀ {F L : Type} [Field F] [Algebra K F] [NormedField L] [Algebra K L]
      {n N : ℕ} [NeZero N] (Q : fieldRows E.total F)
      (label : (Fin n → ZMod N) →+ fieldRows E.total F)
      (σ : F →ₐ[K] L) (x : FullGrid (Fin n) N),
      let P := fun k : Option (Fin n) => (projectAmbient E F (gridBlock Q label x k)).toMul
      let R := fun k : Option (Fin n) =>
        (projectAmbient E L (receivingPoints E σ (gridBlock Q label x k))).toMul
      let bad := fun k : Option (Fin n) =>
        ∃ y : Over.mk (fieldSpecMap K F) ⟶ D, y ≫ j = P k
      (∀ k, (bad k ↔ ∃ y : Over.mk (fieldSpecMap K L) ⟶ D, y ≫ j = R k) ∧
        (bad k ↔ ¬ inChart ((R k).left ≫ f) none) ∧
        ∀ z : Q484.Projection.Veronese.Coord (Fin m) → L,
          Normalized ((R k).left ≫ f) z → (bad k ↔ z none = 0)) ∧
      ∀ {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
        (C : RegularChart E.total base J),
        C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K none) →
        (chartKeep C Q label x ↔ ∀ k, ¬ bad k) := by
  intro K field A E m f closed D j hc cut
  let : IsClosedImmersion j.left := hc.1
  refine ⟨hyperplane_range f none j.left cut, ?_⟩
  intro F L fieldF algF normL algL n N nz Q label σ x P R bad
  have baseLift (k : Option (Fin n)) : bad k ↔
      ((P k).left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K none :=
    relativeChartLift j f none cut (P k)
  have placeLift (k : Option (Fin n)) : bad k ↔ ¬ inChart ((R k).left ≫ f) none :=
    (baseLift k).trans (not_congr (receiving_chart_iff E f none σ (gridBlock Q label x k)).symm)
  constructor
  · intro k
    have eqLift := (placeLift k).trans (relativeChartLift_iff j f none cut (R k)).symm
    exact ⟨eqLift, placeLift k, fun _ hz =>
      eqLift.trans (relativeChartLift_zero j f none cut (R k) hz)⟩
  · intro base J fj C hC
    unfold chartKeep
    rw [hC]
    apply forall_congr'
    intro k
    rw [baseLift k, not_not]
    <;> rfl

end Q484.Local
