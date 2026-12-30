import Mathlib

theorem Q484.Local.n9SameSectionCrossProduct : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X),
    let S := ↥(X.presheaf.stalk x)
    ∀ (M : Type) [AddCommGroup M] [Module S M]
      (φ : M →ₗ[S] S) (ei ej σ : M) (a b : S)
      (Xi Xj : Sˣ), (Xi : S) = φ ei → (Xj : S) = φ ej →
      σ = a • ei → σ = b • ej →
      (Xi : S) * a = (Xj : S) * b := by
  intro X x
  dsimp only
  intro M instM instSM φ ei ej σ a b Xi Xj hi hj ha hb
  have h := congrArg φ (ha.symm.trans hb)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  rw [hi, hj, mul_comm (φ ei) a, mul_comm (φ ej) b]
  exact h
