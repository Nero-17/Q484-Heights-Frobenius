import GeoN29FixedPadicLift
import GeoN32EigenMatrix
import GeoN35Opposite

namespace Q484.Height.GeoN29

theorem eigenRows {E D H : Type} [Field E] [DivisionRing D]
    [Algebra ℚ E] [Algebra ℚ D] (p : ℕ) [Fact p.Prime]
    [AddCommGroup H] [Module ℂ_[p] H]
    (e : AlgebraicClosure ℚ →+* ℂ_[p]) (χ : E →+* AlgebraicClosure ℚ)
    (ι : E →ₐ[ℚ] D) (u : E) (hu : u ≠ 0)
    (P : Dᵐᵒᵖ →+* Module.End ℂ_[p] H)
    (hd : Module.finrank ℂ_[p] H = 2)
    (hsq : ∀ x : H, P (MulOpposite.op (ι u)) (P (MulOpposite.op (ι u)) x) =
      (e (χ u)) ^ 2 • x)
    (hns : ∀ c : ℂ_[p], ¬ ∀ x : H, P (MulOpposite.op (ι u)) x = c • x) :
    ∃ (τ : E →ₐ[ℚ] ℂ_[p]) (b : Module.Basis (Fin 2) ℂ_[p] H)
      (R : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℂ_[p]),
      (∀ x : E, τ x = e (χ x)) ∧ τ u ≠ -(τ u) ∧
      (∀ d : D, R d = (LinearMap.toMatrix b b (P (MulOpposite.op d))).transpose) ∧
      R (ι u) = Matrix.diagonal ![τ u, -τ u] := by
  obtain ⟨τ, hτ⟩ := fixedPadicLift p e χ
  have sep : τ u ≠ -(τ u) := by
    intro h
    have hz : (2 : ℂ_[p]) * τ u = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact hu (τ.injective (((mul_eq_zero.mp hz).resolve_left (by norm_num)).trans (map_zero τ).symm))
  rw [← hτ u] at hsq
  obtain ⟨b, diag, _⟩ :=
    GeoN32EigenMatrix.eigenMatrix (P (MulOpposite.op (ι u))) (τ u) hd hsq sep hns
  letI : Algebra ℚ (Module.End ℂ_[p] H) :=
    Algebra.compHom (Module.End ℂ_[p] H) (algebraMap ℚ ℂ_[p])
  obtain ⟨R, rows, read⟩ := Q484.Height.GeoN35.pullbackMatrix b P.toRatAlgHom
  exact ⟨τ, b, R, hτ, sep, rows, read (ι u) (τ u) diag⟩

end Q484.Height.GeoN29
