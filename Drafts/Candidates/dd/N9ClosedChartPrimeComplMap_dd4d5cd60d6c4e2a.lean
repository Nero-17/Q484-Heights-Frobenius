import Mathlib

open CategoryTheory AlgebraicGeometry

theorem Q484.Local.n9ClosedChartPrimeComplMap
    {Z R : Scheme.{0}} (t : Z ⟶ R) [IsClosedImmersion t] (z : Z)
    (U : R.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (t ⁻¹ᵁ U))
    (hz : z ∈ t ⁻¹ᵁ U) :
    Submonoid.map (t.app U).hom (hU.primeIdealOf ⟨t z, hz⟩).asIdeal.primeCompl =
      (hV.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl := by
  have hp := IsAffineOpen.comap_primeIdealOf_appLE (f := t) (x := z)
    U hU (t ⁻¹ᵁ U) hV le_rfl hz
  rw [Scheme.Hom.appLE_eq_app] at hp
  rw [← hp]
  apply SetLike.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, hx⟩ := t.app_surjective U hU y
    refine ⟨x, ?_, hx⟩
    change (t.app U) x ∉ (hV.primeIdealOf ⟨z, hz⟩).asIdeal
    rw [hx]
    exact hy
