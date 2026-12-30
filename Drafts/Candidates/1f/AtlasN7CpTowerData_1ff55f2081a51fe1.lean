import Q484.Main.FixedMarkedSelection

open CategoryTheory AlgebraicGeometry Filter Q484.Geometry Q484.Readout Q484.Division
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
set_option maxHeartbeats 2400000

theorem atlasN7CpTowerData {K : Type} [Field K] [NumberField K]
    (Ω : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (P : E.points)
    (N : ℕ → ℕ) (hN : ∀ᶠ r in atTop, 0 < N r) (hM : A.MilneFiniteFlat)
    {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : (Fin d → ℂ) ≃ₗ[ℂ] V) (expC : V →+ fieldRows E.total ℂ)
    (onto : Function.Surjective expC)
    (ker : ∀ z : Fin d → ℂ, expC (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) :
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
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  letI : IsGalois K Ω := {}
  obtain ⟨D,_,_,avail,div,_,_,hfield⟩ :=
    Q484.Division.level_family E P N hN hM (towerPoints K Ω ℂ E.total)
      (complexTower_injective Ω E) (complex_torsion_of_milne Ω E hM) e expC onto ker
  obtain ⟨u,hu⟩ := onto (towerPoints K Ω ℂ E.total
    (restrictPoints E.total (fieldPointArrow K Ω) P))
  obtain ⟨Q,label,_,_,data⟩ := marked_grid_choices E P N (fun r => ↥(D r))
    (towerPoints K Ω ℂ E.total) (complexTower_injective Ω E) e expC onto ker u hu avail div
  exact ⟨D,Q,label,hfield,data⟩

#print axioms atlasN7CpTowerData
end Q484.Main
