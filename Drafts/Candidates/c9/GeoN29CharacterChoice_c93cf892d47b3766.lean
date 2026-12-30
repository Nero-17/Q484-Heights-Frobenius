import GeoN29FixedCharacter

namespace Q484.Height.GeoN29

theorem characterChoice {E D H : Type} [Field E] [DivisionRing D]
    [Algebra ℚ E] [Algebra ℚ D] (p : ℕ) [Fact p.Prime]
    [AddCommGroup H] [Module ℂ_[p] H]
    (e : AlgebraicClosure ℚ →+* ℂ_[p]) (χ : E →+* AlgebraicClosure ℚ)
    (dimE : Module.finrank ℚ E = 2) (ι : E →ₐ[ℚ] D)
    (σ : E ≃+* E) (u : E) (hu : u ≠ 0) (neg : σ u = -u)
    (P : Dᵐᵒᵖ →+* Module.End ℂ_[p] H) (b : Module.Basis (Fin 2) ℂ_[p] H)
    (A : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℂ_[p])
    (rows : ∀ d : D, A d = (LinearMap.toMatrix b b (P (MulOpposite.op d))).transpose)
    (j : D) (a : ℂ_[p])
    (h₀ : P (MulOpposite.op (ι u)) (b 0) = a • b 0)
    (h₁ : P (MulOpposite.op (ι u)) (b 1) = (-a) • b 1) :
    ∃ (τ : E →ₐ[ℚ] ℂ_[p]) (τ₀ : E →ₐ[ℚ] ↥(algebraicClosure ℚ ℂ_[p])),
      ((∀ x : E, τ x = e (χ x)) ∨ (∀ x : E, τ x = e (χ (σ x)))) ∧
      τ u = a ∧ (∀ x : E, (τ₀ x : ℂ_[p]) = τ x) ∧ τ u ≠ -τ u ∧
      (∀ x : E, A (ι x) = Matrix.diagonal
        (fun i : Fin 2 => algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p]
          (![τ₀ x, τ₀ (σ x)] i))) ∧
      A j 0 1 = LinearMap.toMatrix b b (P (MulOpposite.op j)) 1 0 := by
  have generator : LinearMap.toMatrix b b (P (MulOpposite.op (ι u))) =
      Matrix.diagonal ![a, -a] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [LinearMap.toMatrix_apply, Matrix.diagonal_apply, h₀, h₁]
  have diag : A (ι u) = Matrix.diagonal ![a, -a] := by
    rw [rows, generator, Matrix.diagonal_transpose]
  obtain ⟨⟨c, _, hc⟩, _⟩ := GeoN33.coordinates dimE σ u hu neg
  obtain ⟨fixed, hf⟩ := fixedPadicLift p e χ
  have sq : A (ι u) ^ 2 = algebraMap ℚ _ c := by
    rw [← map_pow, ← map_pow, hc, ι.commutes, A.commutes]
  have scalar : a ^ 2 = e (χ u) ^ 2 := by
    rw [← hf u, ← map_pow, hc, fixed.commutes]
    rw [diag] at sq
    simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.algebraMap_matrix_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ_[p] => M 0 0) sq
  obtain ⟨ψ, choice, value⟩ : ∃ ψ : E →+* AlgebraicClosure ℚ,
      (ψ = χ ∨ ψ = χ.comp σ.toRingHom) ∧ a = e (ψ u) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp scalar with pos | minus
    · exact ⟨χ, Or.inl rfl, pos⟩
    · refine ⟨χ.comp σ.toRingHom, Or.inr rfl, ?_⟩
      change a = e (χ (σ u))
      rw [neg, map_neg, map_neg, minus]
  rw [value] at generator
  obtain ⟨τ, τ₀, same, restrict, sep, entries⟩ :=
    fixedCharacter p e ψ dimE ι σ u hu neg P b A rows generator
  refine ⟨τ, τ₀, ?_, (same u).trans value.symm, restrict, sep, entries, ?_⟩
  · rcases choice with h | h
    · subst ψ
      exact Or.inl same
    · subst ψ
      exact Or.inr same
  · rw [rows]
    rfl

end Q484.Height.GeoN29
