import GeoN30SwapEntries

namespace Q484.Height.GeoN29

theorem secondCharacter {E D L V : Type} [Field E] [DivisionRing D] [Field L]
    [Algebra ℚ E] [Algebra ℚ D] [Algebra ℚ L]
    [AddCommGroup V] [Module L V] [Algebra ℚ (Module.End L V)]
    (τ : E →ₐ[ℚ] L) (τ₀ : E →ₐ[ℚ] ↥(algebraicClosure ℚ L))
    (ι : E →ₐ[ℚ] D) (σ : E ≃+* E) (u : E) (j : D)
    (b : Module.Basis (Fin 2) L V) (ρ : D →ₐ[ℚ] Module.End L V)
    (R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) L)
    (same : ∀ d : D, R d = LinearMap.toMatrix b b (ρ d))
    (restrict : ∀ x : E, (τ₀ x : L) = τ x)
    (diag : ∀ x : E, R (ι x) = Matrix.diagonal
      (fun r : Fin 2 => algebraMap (↥(algebraicClosure ℚ L)) L (![τ₀ x, τ₀ (σ x)] r)))
    (neg : σ u = -u) (sep : τ u ≠ -τ u) (hj : j ≠ 0)
    (swap : ∀ x : E, j * ι x = ι (σ x) * j) :
    τ (σ u) = -τ u ∧ R (ι u) = Matrix.diagonal ![τ u, -τ u] ∧
    ρ j (b 1) = R j 0 1 • b 0 ∧ R j 0 1 ≠ 0 := by
  have second : τ (σ u) = -τ u := by rw [neg, map_neg]
  have ordered : R (ι u) = Matrix.diagonal ![τ u, -τ u] := by
    rw [diag u]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i
    · exact restrict u
    · exact (restrict (σ u)).trans second
  have exchange : R j * Matrix.diagonal ![τ u, -τ u] =
      Matrix.diagonal ![-τ u, τ u] * R j := by
    have h := congrArg R (swap u)
    rw [map_mul, map_mul, neg, map_neg, map_neg, ordered] at h
    have opposite : -Matrix.diagonal ![τ u, -τ u] = Matrix.diagonal ![-τ u, τ u] := by
      ext i k
      fin_cases i <;> fin_cases k <;> simp [Matrix.diagonal_apply]
    rw [opposite] at h
    exact h
  have zero := (GeoN30.swapDiagonal (R j) (τ u) (-τ u) sep exchange).2
  have col : ρ j (b 1) = R j 0 1 • b 0 := by
    apply b.repr.injective
    ext i
    have entry : b.repr (ρ j (b 1)) i = R j i 1 := by
      rw [same j, LinearMap.toMatrix_apply]
    rw [entry]
    fin_cases i <;> simp [zero]
  refine ⟨second, ordered, col, ?_⟩
  intro hz
  have h := congrArg (ρ (j⁻¹)) col
  have left : ρ (j⁻¹) (ρ j (b 1)) = b 1 := by
    change (ρ (j⁻¹) * ρ j) (b 1) = b 1
    rw [← map_mul, inv_mul_cancel₀ hj, map_one]
    rfl
  rw [left, hz, zero_smul, map_zero] at h
  exact b.ne_zero 1 h

end Q484.Height.GeoN29
