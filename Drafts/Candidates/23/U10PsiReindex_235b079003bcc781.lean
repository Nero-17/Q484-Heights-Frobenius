import Q484.MixedSlots.ThreeGridRepresentatives
import Q484.MixedSlots.ThreeGridFixed

open scoped Classical

theorem Q484.OneEquation.u10PsiReindex :
    ∀ {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Algebra K ℂ] [FiniteDimensional K L] (reps : Finset (L →ₐ[ℚ] ℂ)) (complete : ∀ ρ, ρ ∈ reps ↔ ∃ ψ : L →ₐ[K] ℂ, ψ.restrictScalars ℚ = ρ) (σ₀ : L →ₐ[ℚ] ℂ) (hσ : σ₀ ∈ reps) (R : ↥reps → ↥reps → Prop) (rel : ∀ ρ τ : ↥reps, R ρ τ), reps = Finset.univ.image (fun ψ : L →ₐ[K] ℂ => ψ.restrictScalars ℚ) ∧ ∃! e : (L →ₐ[K] ℂ) ≃ ↥reps, (∀ ψ, (e ψ).val = ψ.restrictScalars ℚ) ∧ (∀ ρ : ↥reps, (e.symm ρ).restrictScalars ℚ = ρ.val) ∧ (∀ ψ : L →ₐ[K] ℂ, ψ.restrictScalars ℚ = σ₀ ↔ ψ = e.symm ⟨σ₀,hσ⟩) ∧ (∀ ψ : L →ₐ[K] ℂ, R ⟨σ₀,hσ⟩ (e ψ) ∧ R (e ψ) ⟨σ₀,hσ⟩) := by
  intro K L _ _ _ _ _ _ _ reps complete σ₀ hσ R rel
  let restrict : (L →ₐ[K] ℂ) → ↥reps := fun ψ =>
    ⟨ψ.restrictScalars ℚ, (complete _).mpr ⟨ψ, rfl⟩⟩
  have bij : Function.Bijective restrict := by
    constructor
    · intro ψ τ eq
      have same : ψ.restrictScalars ℚ = τ.restrictScalars ℚ :=
        congrArg Subtype.val eq
      apply DFunLike.ext
      intro x
      exact congrArg (fun ρ : L →ₐ[ℚ] ℂ => ρ x) same
    · intro ρ
      obtain ⟨ψ, he⟩ := (complete ρ.val).mp ρ.property
      exact ⟨ψ, Subtype.ext he⟩
  let e := Equiv.ofBijective restrict bij
  have forward (ψ : L →ₐ[K] ℂ) : (e ψ).val = ψ.restrictScalars ℚ := rfl
  constructor
  · ext ρ
    rw [complete, Finset.mem_image]
    constructor
    · rintro ⟨ψ, he⟩
      exact ⟨ψ, Finset.mem_univ _, he⟩
    · rintro ⟨ψ, _, he⟩
      exact ⟨ψ, he⟩
  · refine ⟨e, ⟨forward, ?_, ?_, ?_⟩, ?_⟩
    · intro ρ
      rw [← forward, e.apply_symm_apply]
    · intro ψ
      rw [← forward, ← e.apply_eq_iff_eq_symm_apply]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · intro ψ
      exact ⟨rel _ _, rel _ _⟩
    · intro other h
      apply Equiv.ext
      intro ψ
      exact Subtype.ext ((h.1 ψ).trans (forward ψ).symm)
