import Q484.Main.ChartPeriods
import Q484.Readout.PeriodTensor
import Q484.Main.FixedMarkedSelection

open CategoryTheory AlgebraicGeometry Filter Q484.Geometry Q484.Readout Q484.Division
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
set_option maxHeartbeats 2800000

theorem atlasN7CpPeriod {K : Type} [Field K] [NumberField K]
    (Ω : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (P : E.points)
    (N : ℕ → ℕ) (hN : ∀ᶠ r in atTop, 0 < N r) (hM : A.MilneFiniteFlat)
    {d : ℕ} (params : E.parameters (Fin d)) (hc : E.goodParameters params)
    (periods : bostPeriods E)
    (towerData : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : (Fin d → ℂ) ≃ₗ[ℂ] V) (expC : V →+ fieldRows E.total ℂ)
    (onto : Function.Surjective expC)
    (ker : ∀ z : Fin d → ℂ, expC (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a),
    ∃ (D : ℕ → IntermediateField K Ω) (Q : ∀ r, fieldRows E.total (D r))
      (label : ∀ r, (Fin d → ZMod (N r)) →+ fieldRows E.total (D r)),
      (∀ᶠ r in atTop, ∃ Y : fieldRows E.total Ω,
        N r • Y = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        D r = levelField (N r) Y ∧
        (D r).fixingSubgroup = divStabilizer K Ω (N r) Y) ∧
      (∀ᶠ r in atTop,
        N r • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), N r • y = 0 → ∃ x, label r x = y)) :
    ∃ (D : ℕ → IntermediateField K Ω) (Q : ∀ r, fieldRows E.total (D r))
      (label : ∀ r, (Fin d → ZMod (N r)) →+ fieldRows E.total (D r)),
      (∀ᶠ r in atTop, ∃ Y : fieldRows E.total Ω,
        N r • Y = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        D r = levelField (N r) Y ∧
        (D r).fixingSubgroup = divStabilizer K Ω (N r) Y) ∧
      (∀ᶠ r in atTop,
        N r • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), N r • y = 0 → ∃ x, label r x = y) := by
  obtain ⟨expC,basis,comparison,_,onto,_,inc,_,_⟩ := chart_periods E params hc periods
  obtain ⟨e,ker⟩ := period_basis_tensor expC basis comparison inc
  exact towerData e expC onto ker

#print axioms atlasN7CpPeriod
end Q484.Main
