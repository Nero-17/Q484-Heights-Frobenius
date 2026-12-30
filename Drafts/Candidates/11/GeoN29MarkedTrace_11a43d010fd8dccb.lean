import Mathlib

namespace Q484.Height.GeoN29

theorem markedTrace : ∀ {E D R L H : Type} [Field E] [DivisionRing D] [Ring R]
    [Field L] [Algebra ℚ E] [Algebra ℚ D] [Algebra ℚ L]
    [AddCommGroup H] [Module L H]
    (ι : E →ₐ[ℚ] D) (inclD : R →+* D) (α : E) (β : R) (chosen : inclD β = ι α)
    (σ : E ≃+* E) (τ : E →ₐ[ℚ] L)
    (P : Dᵐᵒᵖ →+* Module.End L H)
    (d w : Module.Basis (Fin 2) L H)
    (A : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) L)
    (rows : ∀ x, A x = (LinearMap.toMatrix d d (P (MulOpposite.op x))).transpose)
    (diag : A (ι α) = Matrix.diagonal ![τ α, τ (σ α)]),
    P (MulOpposite.op (inclD β)) (d 0) = τ α • d 0 ∧
    P (MulOpposite.op (inclD β)) (d 1) = τ (σ α) • d 1 ∧
    (LinearMap.toMatrix w w (P (MulOpposite.op (inclD β)))).transpose.trace =
      τ α + τ (σ α) := by
  intro E D R L H _ _ _ _ _ _ _ _ _ ι inclD α β chosen σ τ P d w A rows diag
  rw [chosen]
  have cols : LinearMap.toMatrix d d (P (MulOpposite.op (ι α))) =
      Matrix.diagonal ![τ α, τ (σ α)] := by
    rw [rows] at diag
    simpa only [Matrix.transpose_transpose, Matrix.diagonal_transpose] using
      congrArg Matrix.transpose diag
  have col (j : Fin 2) : P (MulOpposite.op (ι α)) (d j) =
      (![τ α, τ (σ α)] j) • d j := by
    apply d.repr.injective
    ext i
    rw [← LinearMap.toMatrix_apply d d, cols]
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]
  refine ⟨col 0, col 1, ?_⟩
  rw [Matrix.trace_transpose, ← LinearMap.trace_eq_matrix_trace L w,
    LinearMap.trace_eq_matrix_trace L d, cols]
  simp [Matrix.trace, Fin.sum_univ_two]

end Q484.Height.GeoN29
