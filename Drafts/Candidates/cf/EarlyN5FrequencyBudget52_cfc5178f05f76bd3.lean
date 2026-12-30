import EarlyN5AmbientBudget50
import Q484.Arch.Frequency

namespace Q484.Tensor

theorem earlyN5FrequencyBudget52 {d N L R : ℕ} (jets : Finset (Fin d → ℕ))
    (label : ↥jets × (Fin d → ℕ))
    {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] :
    let X := ↥jets × (Fin d → Fin N)
    let cell := fun i : X => Q484.Arch.frequencyBox L R i
    let outside : (X → ℂ) →ₗ[ℂ] ({i : X // cell i ≠ label} → ℂ) :=
      LinearMap.pi (fun i => LinearMap.proj i.val)
    let box := LinearMap.ker outside
    (∀ x, x ∈ box ↔ ∀ i, cell i ≠ label → x i = 0) ∧
    ((∀ U : Submodule ℂ (X → ℂ), (∀ x, x ∈ U ↔ ∀ i, cell i ≠ label → x i = 0) →
      Module.finrank ℂ ((X → ℂ) ⧸ U) = Fintype.card {i : X // cell i ≠ label}) →
      ∀ (S : Submodule ℂ box) (stack : box →ₗ[ℂ] F) (ambient : (X → ℂ) →ₗ[ℂ] E)
        (boundary : ℕ),
      Module.finrank ℂ (box ⧸ S) = Module.finrank ℂ (LinearMap.range stack) →
      R^18 * Module.finrank ℂ (LinearMap.range (ambient.comp box.subtype)) ≤
        R^18 * Module.finrank ℂ (LinearMap.range stack) + boundary →
      R^18 * Fintype.card X ≤ R^18 * (Module.finrank ℂ (LinearMap.range stack) +
        Module.finrank ℂ (LinearMap.ker ambient) +
        Fintype.card {i : X // cell i ≠ label}) + boundary) := by
  intro X cell outside box
  have hbox : ∀ x, x ∈ box ↔ ∀ i, cell i ≠ label → x i = 0 := by
    intro x
    change outside x = 0 ↔ _
    constructor
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
    · intro h
      funext i
      exact h i.val i.property
  refine ⟨hbox, ?_⟩
  intro complement S stack ambient boundary hquot hbudget
  have total := (earlyN5AmbientBudget50 (Pi.basisFun ℂ X) box S stack ambient
    R boundary hquot hbudget).2
  rw [complement box hbox] at total
  exact total

end Q484.Tensor
