import Mathlib

namespace Q484.Height.GeoN29

theorem fixedPadicLift {E : Type} [Field E] [Algebra ℚ E]
    (p : ℕ) [Fact p.Prime] (e : AlgebraicClosure ℚ →+* ℂ_[p])
    (χ : E →+* AlgebraicClosure ℚ) :
    ∃ τ : E →ₐ[ℚ] ℂ_[p], ∀ x : E, τ x = e (χ x) := by
  have h : (e.comp χ).comp (algebraMap ℚ E) = algebraMap ℚ ℂ_[p] :=
    Subsingleton.elim _ _
  exact ⟨{ e.comp χ with commutes' := fun q => DFunLike.congr_fun h q }, fun _ => rfl⟩

theorem fixedSubfield (p : ℕ) [Fact p.Prime] (e : AlgebraicClosure ℚ →+* ℂ_[p])
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    ∃ τ : E →ₐ[ℚ] ℂ_[p], ∀ x : E, τ x = e (x : AlgebraicClosure ℚ) := by
  exact fixedPadicLift p e E.val.toRingHom

theorem fixedBeforeBasis {E D V : Type} [Field E] [DivisionRing D]
    [Algebra ℚ E] [Algebra ℚ D] (p : ℕ) [Fact p.Prime]
    [AddCommGroup V] [Module ℂ_[p] V]
    (e : AlgebraicClosure ℚ →+* ℂ_[p]) (χ : E →+* AlgebraicClosure ℚ)
    (ι : E →ₐ[ℚ] D) (u : E) (c : ℚ) (hu : u ≠ 0) (hs : u ^ 2 = algebraMap ℚ E c) :
    letI : Algebra ℚ (Module.End ℂ_[p] V) :=
      Algebra.compHom (Module.End ℂ_[p] V) (algebraMap ℚ ℂ_[p])
    ∀ (embedding : ∀ (τ : E →ₐ[ℚ] ℂ_[p]) (i : E →ₐ[ℚ] D)
      (ρ : D →ₐ[ℚ] Module.End ℂ_[p] V) (v : E) (d : ℚ),
      v ≠ 0 → v ^ 2 = algebraMap ℚ E d →
      τ v ≠ -(τ v) ∧ ∀ x : V, ρ (i v) (ρ (i v) x) = (τ v) ^ 2 • x),
    ∃ τ : E →ₐ[ℚ] ℂ_[p], (∀ y : E, τ y = e (χ y)) ∧
      ∀ ρ : D →ₐ[ℚ] Module.End ℂ_[p] V,
        e (χ u) ≠ -(e (χ u)) ∧ ∀ x : V, ρ (ι u) (ρ (ι u) x) = e (χ u) ^ 2 • x :=
  letI : Algebra ℚ (Module.End ℂ_[p] V) :=
    Algebra.compHom (Module.End ℂ_[p] V) (algebraMap ℚ ℂ_[p])
  fun embedding => by
    obtain ⟨τ, hτ⟩ := fixedPadicLift p e χ
    refine ⟨τ, hτ, fun ρ => ?_⟩
    rw [← hτ u]
    exact embedding τ ι ρ u c hu hs

end Q484.Height.GeoN29
