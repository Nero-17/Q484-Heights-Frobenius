import Mathlib

namespace Q484.Height.GeoN29

theorem referenceCharacterRows : ∀ {R L H D A E : Type} [CommRing R] [Field L] [Algebra R L]
    [AddCommGroup H] [Module L H] [Ring D] [DivisionRing A]
    [Field E] [Algebra ℚ E] [Algebra ℚ A] [Algebra ℚ L]
    (ι : E →ₐ[ℚ] A) (inclD : D →+* A) (β : D) (α : E) (chosen : inclD β = ι α)
    (τ : E →ₐ[ℚ] L) (σ : E ≃+* E)
    (P : Aᵐᵒᵖ →+* Module.End L H) (d w : Module.Basis (Fin 2) L H)
    (ρ : A → Matrix (Fin 2) (Fin 2) L)
    (rows : ∀ x, ρ x = (LinearMap.toMatrix w w (P (MulOpposite.op x))).transpose)
    (Y₀ : Matrix (Fin 2) (Fin 2) R) (reference : Y₀.map (algebraMap R L) = ρ (inclD β))
    (r s : ℚ) (a : L)
    (values : algebraMap ℚ L r + algebraMap ℚ L s * a = τ α ∧
      algebraMap ℚ L r - algebraMap ℚ L s * a = τ (σ α))
    (columns : P (MulOpposite.op (ι α)) (d 0) = (algebraMap ℚ L r + algebraMap ℚ L s * a) • d 0 ∧
      P (MulOpposite.op (ι α)) (d 1) = (algebraMap ℚ L r - algebraMap ℚ L s * a) • d 1),
    Matrix.vecMul (w.repr (d 0)) (Y₀.map (algebraMap R L)) = τ α • w.equivFun (d 0) ∧
    Matrix.vecMul (w.repr (d 1)) (Y₀.map (algebraMap R L)) = τ (σ α) • w.equivFun (d 1) := by
  intro R L H D A E _ _ _ _ _ _ _ _ _ _ _ ι inclD β α chosen τ σ P d w ρ rows Y₀ reference r s a values columns
  rw [reference, chosen, rows]
  constructor
  · rw [Matrix.vecMul_transpose, LinearMap.toMatrix_mulVec_repr, columns.1, values.1]
    exact w.equivFun.map_smul (τ α) (d 0)
  · rw [Matrix.vecMul_transpose, LinearMap.toMatrix_mulVec_repr, columns.2, values.2]
    exact w.equivFun.map_smul (τ (σ α)) (d 1)

end Q484.Height.GeoN29
