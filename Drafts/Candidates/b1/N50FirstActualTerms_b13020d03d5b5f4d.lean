import Q484.TraceFull.AsymExtras
import Q484.Scales.CriterionBudget

namespace Q484.Unnumbered
open Filter Q484.Scales
open scoped NumberField Classical
theorem n50FirstActualTerms :
(∀ {seq : ℕ → ℕ} (hm : Tendsto seq atTop atTop) {k : ℕ} (hk : 0 < k) (e : ℕ),
  ∀ᶠ i in atTop,
    ∀ {F : Type} [Field F] [NumberField F],
    (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (seq i : ℝ)^e →
    let places : Finset (Ideal (𝓞 F)) := {⊥};
    Fintype.card (↥places × Unit × (F →ₐ[ℚ] ℂ)) = Module.finrank ℚ F ∧
    Fintype.card (↥places × Unit × (F →ₐ[ℚ] ℂ)) ≤ 2^(auxU k (seq i))) := by
  intro seq hm k hk e
  filter_upwards [hm.eventually (Q484.Scales.grid_size hk e)] with i hi
  intro F _ _ hfield places
  have hcard : Fintype.card (↥places × Unit × (F →ₐ[ℚ] ℂ)) =
      Fintype.card (F →ₐ[ℚ] ℂ) := by
    simp [places, Fintype.card_prod]
  rw [hcard]
  exact ⟨by rw [AlgHom.card], (Q484.TraceFull.fieldExtras hfield).trans hi⟩
end Q484.Unnumbered
