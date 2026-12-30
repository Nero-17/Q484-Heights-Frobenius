import EarlyN5StackIso51
import EarlyN5AmbientBudget50

namespace Q484.Tensor
open Q484.Smooth
open scoped Classical

theorem earlyN5StackBudget52 {E F T I₁ I₂ X : Type}
    [AddCommGroup T] [Module ℂ T] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Fintype F] [Fintype X]
    (basis : Module.Basis X ℂ E) (R : ℕ)
    (d J L k m : ℕ) (box : Submodule ℂ E) (direction : T)
    (differential : T →ₗ[ℂ] (E →ₗ[ℂ] (F × ↥(jetIndices d J) → ℂ)))
    (left : I₁ → F × ↥(jetIndices d J)) (right : I₂ → F × ↥(jetIndices d J))
    (hl : ∀ i, (left i).2.val ∈ jetIndices d (J-L^k*m))
    (hr : ∀ i, (right i).2.val ∈ jetIndices d (J-L^k*m))
    (cover : ∀ z : F × ↥(jetIndices d J), z.2.val ∈ jetIndices d (J-L^k*m) →
      (∃ i, left i = z) ∨ (∃ i, right i = z)) :
    let tensor := (differential direction).comp box.subtype
    let allRows := LinearMap.pi (fun z : {z : F × ↥(jetIndices d J) //
      z.2.val ∈ jetIndices d (J-L^k*m)} =>
      (LinearMap.proj z.val : (F × ↥(jetIndices d J) → ℂ) →ₗ[ℂ] ℂ).comp tensor)
    let stack : box →ₗ[ℂ] ((I₁ → ℂ) × (I₂ → ℂ)) :=
      (LinearMap.pi (fun i =>
        (LinearMap.proj (left i) : (F × ↥(jetIndices d J) → ℂ) →ₗ[ℂ] ℂ).comp tensor)).prod
      (LinearMap.pi (fun i =>
        (LinearMap.proj (right i) : (F × ↥(jetIndices d J) → ℂ) →ₗ[ℂ] ℂ).comp tensor))
    let S := LinearMap.ker allRows
    R^18 * Module.finrank ℂ (LinearMap.range tensor) ≤
      R^18 * Module.finrank ℂ (LinearMap.range stack) + Fintype.card F * (jetIndices d J).card →
    LinearMap.ker stack = S ∧
    R^18 * Module.finrank ℂ S ≤ R^18 * Module.finrank ℂ (LinearMap.ker (differential direction)) +
      Fintype.card F * (jetIndices d J).card ∧
    R^18 * Fintype.card X ≤ R^18 * (Module.finrank ℂ (LinearMap.range stack) +
      Module.finrank ℂ (LinearMap.ker (differential direction)) + Module.finrank ℂ (E ⧸ box)) +
        Fintype.card F * (jetIndices d J).card := by
  intro tensor allRows stack S hbudget
  obtain ⟨hs, _, _, hquot⟩ :=
    earlyN5StackIso51 d J L k m box direction differential left right hl hr cover
  exact ⟨hs, earlyN5AmbientBudget50 basis box S stack (differential direction) R
    (Fintype.card F * (jetIndices d J).card) hquot hbudget⟩

end Q484.Tensor
