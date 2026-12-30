import Mathlib

namespace Q484.Height.GeoN29

theorem padicLift {E : Type} [Field E] [Algebra ℚ E]
    (p : ℕ) [Fact p.Prime] (dimE : Module.finrank ℚ E = 2) :
    ∃ χ : E →ₐ[ℚ] AlgebraicClosure ℚ,
      ∃ κ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p],
        ∃ τ : E →ₐ[ℚ] ℂ_[p], ∀ x : E, τ x = κ (χ x) := by
  letI : FiniteDimensional ℚ E :=
    FiniteDimensional.of_finrank_pos (by omega : 0 < Module.finrank ℚ E)
  let χ : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let κ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  exact ⟨χ, κ, κ.comp χ, fun _ => rfl⟩

theorem beforeBasis {E D V : Type} [Field E] [DivisionRing D]
    [Algebra ℚ E] [Algebra ℚ D] (p : ℕ) [Fact p.Prime]
    [AddCommGroup V] [Module ℂ_[p] V]
    (dimE : Module.finrank ℚ E = 2) (ι : E →ₐ[ℚ] D) :
    letI : Algebra ℚ (Module.End ℂ_[p] V) :=
      Algebra.compHom (Module.End ℂ_[p] V) (algebraMap ℚ ℂ_[p])
    ∀ (embedding : ∀ (τ : E →ₐ[ℚ] ℂ_[p]) (i : E →ₐ[ℚ] D)
      (ρ : D →ₐ[ℚ] Module.End ℂ_[p] V) (u : E) (c : ℚ),
      u ≠ 0 → u ^ 2 = algebraMap ℚ E c →
      τ u ≠ -(τ u) ∧ ∀ x : V, ρ (i u) (ρ (i u) x) = (τ u) ^ 2 • x),
    ∃ χ : E →ₐ[ℚ] AlgebraicClosure ℚ,
      ∃ κ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p],
        ∃ τ : E →ₐ[ℚ] ℂ_[p], (∀ y : E, τ y = κ (χ y)) ∧
          ∀ (ρ : D →ₐ[ℚ] Module.End ℂ_[p] V) (u : E) (c : ℚ),
            u ≠ 0 → u ^ 2 = algebraMap ℚ E c →
            τ u ≠ -(τ u) ∧ ∀ x : V, ρ (ι u) (ρ (ι u) x) = (τ u) ^ 2 • x :=
  letI : Algebra ℚ (Module.End ℂ_[p] V) :=
    Algebra.compHom (Module.End ℂ_[p] V) (algebraMap ℚ ℂ_[p])
  fun embedding => by
    obtain ⟨χ, κ, τ, hτ⟩ := padicLift p dimE
    exact ⟨χ, κ, τ, hτ, embedding τ ι⟩

end Q484.Height.GeoN29
