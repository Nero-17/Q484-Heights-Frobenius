import Mathlib

theorem Q484.Local.n9StalkFrameCoordinateUnits :
∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X),
    let S := ↥(X.presheaf.stalk x)
    ∀ (M : Type) [AddCommGroup M] [Module S M]
      (φ : M ≃ₗ[S] S) (ei ej : M)
      (hi : ∃ r : S, r • ei = φ.symm 1)
      (hj : ∃ r : S, r • ej = φ.symm 1),
      ∃ Xi Xj : Sˣ, (Xi : S) = φ ei ∧ (Xj : S) = φ ej := by
  intro X x
  dsimp only
  intro M _ _ φ ei ej hi hj
  have unit : ∀ e : M, (∃ r : ↥(X.presheaf.stalk x), r • e = φ.symm 1) →
      IsUnit (φ e) := by
    rintro e ⟨r, hr⟩
    refine isUnit_iff_exists_inv'.mpr ⟨r, ?_⟩
    simpa only [map_smul, smul_eq_mul, LinearEquiv.apply_symm_apply] using congrArg φ hr
  obtain ⟨Xi, hXi⟩ := unit ei hi
  obtain ⟨Xj, hXj⟩ := unit ej hj
  exact ⟨Xi, Xj, hXi, hXj⟩
