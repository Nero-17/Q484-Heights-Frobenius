import GeoN29FirstCharacter
import GeoN29FixedPadicLift
import GeoN33Coordinates

namespace Q484.Height.GeoN29

theorem fixedCharacter {E D H : Type} [Field E] [DivisionRing D]
    [Algebra ℚ E] [Algebra ℚ D] (p : ℕ) [Fact p.Prime]
    [AddCommGroup H] [Module ℂ_[p] H]
    (e : AlgebraicClosure ℚ →+* ℂ_[p]) (χ : E →+* AlgebraicClosure ℚ)
    (dimE : Module.finrank ℚ E = 2) (ι : E →ₐ[ℚ] D)
    (σ : E ≃+* E) (u : E) (hu : u ≠ 0) (neg : σ u = -u)
    (P : Dᵐᵒᵖ →+* Module.End ℂ_[p] H) (b : Module.Basis (Fin 2) ℂ_[p] H)
    (A : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℂ_[p])
    (rows : ∀ d : D, A d = (LinearMap.toMatrix b b (P (MulOpposite.op d))).transpose)
    (generator : LinearMap.toMatrix b b (P (MulOpposite.op (ι u))) =
      Matrix.diagonal ![e (χ u), -e (χ u)]) :
    ∃ (τ : E →ₐ[ℚ] ℂ_[p]) (τ₀ : E →ₐ[ℚ] ↥(algebraicClosure ℚ ℂ_[p])),
      (∀ x : E, τ x = e (χ x)) ∧ (∀ x : E, (τ₀ x : ℂ_[p]) = τ x) ∧
      τ u ≠ -τ u ∧ ∀ x : E, A (ι x) = Matrix.diagonal
        (fun i : Fin 2 => algebraMap (↥(algebraicClosure ℚ ℂ_[p])) ℂ_[p]
          (![τ₀ x, τ₀ (σ x)] i)) := by
  have diag : A (ι u) = Matrix.diagonal ![e (χ u), -e (χ u)] := by
    rw [rows, generator, Matrix.diagonal_transpose]
  obtain ⟨τ, τ₀, restrict, first, sep, _⟩ :=
    firstCharacter dimE ι A u hu (e (χ u)) diag
  obtain ⟨fixed, hfixed⟩ := fixedPadicLift p e χ
  obtain ⟨_, span⟩ := GeoN33.coordinates dimE σ u hu neg
  have same (x : E) : τ x = e (χ x) := by
    rw [← hfixed x]
    obtain ⟨r, s, hx⟩ := span x
    rw [hx, map_add, map_mul, map_add, map_mul, τ.commutes, τ.commutes,
      fixed.commutes, fixed.commutes, first, hfixed]
  refine ⟨τ, τ₀, same, restrict, sep, ?_⟩
  intro x
  have coordinates : A (ι x) = Matrix.diagonal ![τ x, τ (σ x)] := by
    obtain ⟨r, s, hx⟩ := span x
    have fixQ (q : ℚ) : σ (algebraMap ℚ E q) = algebraMap ℚ E q := by simp
    rw [hx, map_add ι, map_mul ι, ι.commutes, ι.commutes, map_add A, map_mul A,
      A.commutes, A.commutes, diag, map_add σ, map_mul σ, fixQ, fixQ, neg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.algebraMap_matrix_apply, τ.commutes, first]
  rw [coordinates]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i
  · exact (restrict x).symm
  · exact (restrict (σ x)).symm

end Q484.Height.GeoN29
